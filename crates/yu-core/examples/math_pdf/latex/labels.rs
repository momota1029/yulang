//! A migration map can restore the spelling of a destination. All checks
//! and cross-reference lookups still use the live Yumark handle.
use super::{Index, text::label_key};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    sync::Arc,
};

#[derive(Clone)]
pub(super) struct Destination {
    original: String,
    aliases: BTreeSet<String>,
}
pub(super) type Keys = BTreeMap<String, Destination>;

fn safe(s: &str) -> bool {
    !s.is_empty() && s.len() <= 200 && s != "-" && label_key(s) == s
}

// Discard both sides of an ambiguous choice. An identical pair can
// occur twice when a group and its final row share a label.
pub(super) fn keys(pairs: &[(String, String)], aliases: &[(String, String)]) -> Arc<Keys> {
    let mut originals = BTreeMap::new();
    let mut targets = BTreeMap::new();
    let mut ambiguous = BTreeSet::new();
    for (target, original) in pairs {
        let handle = !target.is_empty()
            && target.len() <= 96
            && target
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_');
        let point = target.strip_prefix("point-") == Some(original);
        if !(handle || point) || !safe(original) {
            continue;
        }
        if targets
            .insert(target, original)
            .is_some_and(|seen| seen != original)
        {
            ambiguous.insert(target);
        }
        if let Some(other) = originals.insert(original, target)
            && other != target
        {
            ambiguous.extend([other, target]);
        }
    }
    let mut keys: Keys = targets
        .into_iter()
        .filter(|(target, _)| !ambiguous.contains(target))
        .map(|(target, original)| {
            (
                target.clone(),
                Destination {
                    original: original.clone(),
                    aliases: BTreeSet::new(),
                },
            )
        })
        .collect();
    let mut unique = BTreeMap::new();
    for (alias, primary) in aliases {
        if safe(alias) && !originals.contains_key(alias) {
            unique
                .entry(alias)
                .and_modify(|seen| {
                    if *seen != Some(primary) {
                        *seen = None;
                    }
                })
                .or_insert(Some(primary));
        }
    }
    for (alias, primary) in unique {
        if let Some(key) = primary.and_then(|p| originals.get(p))
            && let Some(dest) = keys.get_mut(*key)
        {
            dest.aliases.insert(alias.clone());
        }
    }
    Arc::new(keys)
}

impl Index {
    pub(super) fn source_name<'a>(&'a self, name: &'a str) -> &'a str {
        self.source_keys.get(name).map_or(name, |d| &d.original)
    }
    pub(super) fn label_key(&self, name: &str) -> String {
        label_key(self.source_name(name))
    }

    pub(super) fn label_commands(&self, name: &str, family: &str) -> String {
        let mut result = format!(r"\label{{{}}}", self.label_key(name));
        let cmd = if family == "equation" {
            "alsoLabel"
        } else {
            "label"
        };
        if let Some(dest) = self.source_keys.get(name) {
            for alias in &dest.aliases {
                write!(result, r"\{cmd}{{{alias}}}").unwrap();
            }
        }
        result
    }

    // amsmath measures an alignment before it steps its counters. Its
    // public \label is deferred, and writing a second one would replace
    // the first. Attach each extra key to the actual label write instead.
    pub(super) fn alias_preamble(&self, out: &mut String) {
        if self.source_keys.iter().any(|(name, dest)| {
            !dest.aliases.is_empty() && self.labels.get(name).is_some_and(|(f, _)| f == "equation")
        }) {
            out.push_str(
                r"\makeatletter
\newcommand*{\alsoLabel}[1]{%
  \ifmeasuring@\else
    \AddToHookNext{label}{\ltx@label{#1}}%
  \fi}
\makeatother
",
            );
        }
    }

    // Keep external references and unresolved names distinct from local
    // labels, also when one of them happens to be a proposed spelling.
    pub(super) fn without_conflicts(&self) -> Option<Arc<Keys>> {
        if self.source_keys.is_empty() {
            return None;
        }
        let pending: BTreeSet<_> = self
            .references
            .iter()
            .filter(|(_, want)| want.starts_with("tex-missing-"))
            .map(|(name, _)| name)
            .collect();
        let free = |key: &String| {
            !self.labels.contains_key(key)
                && !self.external.contains_key(key)
                && !pending.contains(key)
        };
        let valid = |name: &String, dest: &Destination| {
            self.labels.get(name).is_some_and(|(family, _)| {
                family != "tex-bib"
                    && (!name.starts_with("point-")
                        || matches!(family.as_str(), "texpoint" | "algorithm"))
            }) && (&dest.original == name || free(&dest.original))
        };
        if self
            .source_keys
            .iter()
            .all(|(n, d)| valid(n, d) && d.aliases.iter().all(free))
        {
            return None;
        }
        let mut kept = self.source_keys.as_ref().clone();
        kept.retain(|name, dest| {
            dest.aliases.retain(free);
            valid(name, dest)
        });
        Some(Arc::new(kept))
    }
}

#[cfg(test)]
mod tests {
    use super::super::{export, with_labels};

    fn mapped(input: &str, labels: &[(&str, &str)]) -> String {
        let pairs = labels
            .iter()
            .map(|(a, b)| (a.to_string(), b.to_string()))
            .collect::<Vec<_>>();
        with_labels(input, &[], Default::default(), &[], &pairs, &[]).unwrap()
    }

    #[test]
    fn forward_links_and_equations_keep_the_original_spelling() {
        let input = concat!(
            "auto-ref 1 \n\n|sec_a_b\ntext 1 text-link\nsec_a_b_2\n|Read more\n",
            "page 1 \nsec_a_b_2\n|8888\n",
            "auto-ref 1 tex-paren\n\n|eq_e\n",
            "division 1 section\nsec_a_b\n|First\n",
            "division 1 section\nsec_a_b_2\n|Second\n",
            "display 1 \n\n|<mrow><mi>x</mi><label>eq_e</label></mrow>\n",
            "code-block 1 listing\nlisting text\n|\\ref{sec_a_b}\n",
            "citation 1 \n\n|eq_e\ncatalogue 1 \n\n|\nwork 1 \nTest\n|eq_e\t[1]\tTitle\n"
        );
        let tex = mapped(
            input,
            &[
                ("sec_a_b", "sec:a-b"),
                ("sec_a_b_2", "sec:a.b"),
                ("eq_e", "eq:e"),
            ],
        );
        for part in [
            r"\ref{sec:a-b}",
            r"\hyperref[sec:a.b]{Read more}",
            r"\pageref{sec:a.b}",
            r"\label{sec:a-b}",
            r"\label{sec:a.b}",
            r"\label{eq:e}",
            r"\eqref{eq:e}",
            r"\ref{sec_a_b}",
            r"\cite{eq_e}",
            r"\bibitem{eq_e}",
        ] {
            assert!(tex.contains(part), "{part:?} missing in {tex}");
        }
        assert_eq!(tex.matches(r"\ref{sec_a_b}").count(), 1);
        assert!(export(input).unwrap().contains(r"\label{sec_a_b}"));
    }

    #[test]
    fn collisions_with_live_math_and_missing_targets_are_local() {
        let input = concat!(
            "auto-ref 1 tex-number\n\n|sec_first\n",
            "division 1 section\nsec_first\n|First\n",
            "display 1 \n\n|<mrow><mi>x</mi><label>eq:i</label></mrow>\n",
            "text 1 tex-missing-ref\nsec:missing\n|??\n",
            "division 1 section\nsec_last\n|Last\n",
            "division 1 section\nsec_third\n|Third\n"
        );
        let tex = mapped(
            input,
            &[
                ("sec_first", "eq:i"),
                ("sec_last", "sec:missing"),
                ("sec_third", "ch:03"),
            ],
        );
        assert!(tex.contains(r"\ref{sec_first}"));
        assert!(tex.contains(r"\label{sec_first}"));
        assert_eq!(tex.matches(r"\label{eq:i}").count(), 1);
        assert!(tex.contains(r"\label{sec_last}"));
        assert!(tex.contains(r"\ref{sec:missing}"));
        assert!(tex.contains(r"\label{ch:03}"));
    }

    #[test]
    fn aliases_follow_live_counters_and_avoid_aliasing_other_objects() {
        let input = concat!(
            "text 1 text-link\npoint-note:p\n|jump\n",
            "division 1 section\nstart\n|First\n",
            "display 1 \n\n|<mrow><mi>x</mi><label>eq_a</label></mrow>\n",
            "caption 1 texpoint\npoint-note:p\n|\n",
            "division 1 section\nother\n|New\n",
        );
        let pairs = [
            ("start", "ch:a"),
            ("eq_a", "eq:a"),
            ("point-note:p", "note:p"),
        ]
        .map(|(a, b)| (a.to_owned(), b.to_owned()));
        let aliases = [
            ("ch:other", "ch:a"),
            ("eq:b", "eq:a"),
            ("eq:c", "eq:a"),
            ("old", "note:p"),
            ("ambiguous", "eq:a"),
            ("ambiguous", "ch:a"),
            ("other", "ch:a"),
            ("ch:a", "eq:a"),
            (r"x}\input{a", "eq:a"),
        ]
        .map(|(a, b)| (a.to_owned(), b.to_owned()));
        let tex = with_labels(input, &[], Default::default(), &[], &pairs, &aliases).unwrap();
        assert!(tex.contains(r"\label{ch:a}\label{ch:other}"));
        assert!(tex.contains(r"\label{eq:a}\alsoLabel{eq:b}\alsoLabel{eq:c}"));
        assert!(tex.contains(r"\hyperref[note:p]{jump}"));
        assert!(tex.contains(r"\label{note:p}\label{old}"));
        assert!(!tex.contains("ambiguous") && !tex.contains(r"\input{"));
        assert_eq!(tex.matches(r"\label{other}").count(), 1);
        assert_eq!(tex.matches(r"\newcommand*{\alsoLabel}").count(), 1);
        assert!(!export(input).unwrap().contains("alsoLabel"));
    }

    #[test]
    fn labels_with_paths_or_equals_are_distinct_from_citation_keys() {
        let input = concat!(
            "auto-ref 1 tex-number\n\n|sec_item\n",
            "text 1 text-link\nsec_item\n|Here\n",
            "division 1 section\nsec_item\n|First\n"
        );
        let tex = mapped(input, &[("sec_item", "section/part/p=1")]);
        assert!(tex.contains(r"\label{section/part/p=1}"));
        assert!(tex.contains(r"\ref{section/part/p=1}"));
        assert!(tex.contains(r"\hyperref[section/part/p=1]{Here}"));
        assert_ne!(super::super::key("section/part/p=1"), "section/part/p=1");
    }

    #[test]
    fn ambiguous_and_unsafe_keys_never_change_output() {
        let input = "division 1 section\na\n|First\ndivision 1 section\nb\n|Second\n";
        let original = export(input).unwrap();
        for invalid in [
            "",
            "yu:00",
            "bad%",
            r"a}\input{secret",
            "a,b",
            "a[b]",
            "a b",
        ] {
            assert_eq!(mapped(input, &[("a", invalid)]), original);
        }
        assert_eq!(mapped(input, &[("a", "x"), ("b", "x")]), original);
        assert_eq!(mapped(input, &[("a", "x"), ("a", "y")]), original);
        assert!(mapped(input, &[("a", "x"), ("a", "x")]).contains(r"\label{x}"));
    }

    #[test]
    fn forward_frame_links_use_the_same_keys_as_destinations() {
        let input = concat!(
            "slide-start 1 \n\n|\nslide-title-end 1 \n\n|\n",
            "paragraph 1 \n\n|\nauto-ref 1 \n\n|second\npage 1 \nsecond\n|8888\nslide-end 1 \n\n|\n",
            "slide-start 1 \n\n|\nslide-title-end 1 \n\n|\n",
            "slide-label 1 \n\n|second\nparagraph 1 \n\n|\ntext 1 \n\n|Body\nslide-end 1 \n\n|\n"
        );
        let tex = mapped(input, &[("second", "frm:abc-2")]);
        assert!(tex.contains(r"\ref{frm:abc-2}\hyperref[frm:abc-2]{\pageref*{frm:abc-2}}"));
        assert!(tex.contains(r"\label{frm:abc-2}"));
    }
}
