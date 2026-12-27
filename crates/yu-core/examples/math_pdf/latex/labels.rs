//! A migration map can restore the spelling of a destination. All checks
//! and cross-reference lookups still use the live Yumark handle.
use super::{Index, text::label_key};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

pub(super) type Keys = Arc<BTreeMap<String, String>>;

pub(super) fn keys(pairs: &[(String, String)]) -> Keys {
    let mut originals = BTreeMap::new();
    let mut targets = BTreeMap::new();
    let mut ambiguous = BTreeSet::new();
    for (target, original) in pairs {
        if target.is_empty()
            || target.len() > 96
            || !target
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            || original.is_empty()
            || original.len() > 128
            || original == "-"
            || label_key(original) != *original
        {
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
    Arc::new(
        targets
            .into_iter()
            .filter(|(target, original)| target != original && !ambiguous.contains(target))
            .map(|(target, original)| (target.clone(), original.clone()))
            .collect(),
    )
}

impl Index {
    pub(super) fn source_name<'a>(&'a self, name: &'a str) -> &'a str {
        self.source_keys.get(name).map_or(name, String::as_str)
    }
    pub(super) fn label_key(&self, name: &str) -> String {
        label_key(self.source_name(name))
    }

    // Keep external references and unresolved names distinct from local
    // labels, also when one of them happens to be a proposed spelling.
    pub(super) fn without_conflicts(&self) -> Option<Keys> {
        if self.source_keys.is_empty() {
            return None;
        }
        let pending: BTreeSet<_> = self
            .references
            .iter()
            .filter(|(_, want)| want.starts_with("tex-missing-"))
            .map(|(name, _)| name)
            .collect();
        let valid = |name: &String, original: &String| {
            self.labels
                .get(name)
                .is_some_and(|(family, _)| family != "tex-bib")
                && !self.labels.contains_key(original)
                && !self.external.contains_key(original)
                && !pending.contains(original)
        };
        if self.source_keys.iter().all(|(n, o)| valid(n, o)) {
            return None;
        }
        let mut kept = self.source_keys.as_ref().clone();
        kept.retain(|n, o| valid(n, o));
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
        with_labels(input, &[], Default::default(), &[], &pairs).unwrap()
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
        assert!(tex.contains(r"\ref{frm:abc-2}\pageref{frm:abc-2}"));
        assert!(tex.contains(r"\label{frm:abc-2}"));
    }
}
