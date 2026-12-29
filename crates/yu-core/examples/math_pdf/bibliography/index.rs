//! An index of the most recent rendered catalogue, independent of the
//! last successful PDF. A missing key still leaves a complete list of works.
use super::citation::Form;
use super::{BTreeMap, Error, Observe, Path, Range, SourceFile, literal};
use std::ops::Bound::{Included, Unbounded};
use std::path::PathBuf;

#[derive(Default)]
pub(crate) struct Index {
    works: BTreeMap<String, Entry>,
    citations: BTreeMap<PathBuf, BTreeMap<usize, (String, Form)>>,
}

struct Entry {
    target: Option<(PathBuf, Range<usize>)>,
    summary: String,
}

impl Index {
    pub(crate) fn resolve(
        &mut self,
        commands: String,
        source: &str,
        files: &[SourceFile],
    ) -> Result<String, Error> {
        let mut reader = Reader {
            source,
            files,
            index: Self::default(),
        };
        let result = super::resolve(commands, &mut reader);
        // Only a missing key is diagnosed after all declarations were read.
        if result
            .as_ref()
            .err()
            .is_none_or(|err| err.missing.is_some())
        {
            *self = reader.index;
        } else {
            *self = Self::default();
        }
        result
    }

    pub(crate) fn at(&self, file: &Path, cursor: usize) -> Option<(&str, usize)> {
        self.site(file, cursor)
            .map(|(key, inside, _)| (key, inside))
    }

    fn site(&self, file: &Path, cursor: usize) -> Option<(&str, usize, Form)> {
        let (&start, (key, form)) = self.citations.get(file)?.range(..=cursor).next_back()?;
        let inside = cursor - start;
        key.is_char_boundary(inside).then_some((key, inside, *form))
    }

    pub(crate) fn query(&self, file: &Path, cursor: usize, complete: bool) -> Option<String> {
        let (key, inside, form) = self.site(file, cursor)?;
        let prefix = &key[..inside];
        if !complete {
            return serde_json::to_string(
                &self.works.get(key).and_then(|work| work.target.as_ref()),
            )
            .ok();
        }
        // The textarea uses UTF-16. Send distances from the caret, so a
        // query never has to scan a chapter to convert the start offset.
        #[derive(serde::Serialize)]
        struct Keys<'a> {
            before: usize,
            after: usize,
            keys: Vec<(&'a str, &'a str)>,
        }
        let keys = self
            .works
            .range::<str, _>((Included(prefix), Unbounded))
            .take_while(|(name, _)| name.starts_with(prefix))
            .filter(|(name, _)| form.accepts(name))
            .map(|(name, entry)| (name.as_str(), entry.summary.as_str()))
            .collect();
        serde_json::to_string(&Keys {
            before: prefix.encode_utf16().count(),
            after: key[inside..].encode_utf16().count(),
            keys,
        })
        .ok()
    }
}

struct Reader<'a> {
    source: &'a str,
    files: &'a [SourceFile],
    index: Index,
}

impl Reader<'_> {
    fn location(&self, site: &str) -> Option<(PathBuf, Range<usize>, &str)> {
        let (is_text, range, file) =
            super::super::origins::site(site, self.source, self.files).ok()?;
        if is_text {
            return None;
        }
        Some((
            file.map_or(Path::new("main.yu"), |f| &**f).to_owned(),
            range,
            file.map_or(self.source, SourceFile::text),
        ))
    }
}

impl Observe for Reader<'_> {
    fn citation(&mut self, key: &str, site: Option<&str>) {
        if let Some((path, span, text)) = site.and_then(|s| self.location(s))
            && let Some(range) = literal(text, &span, key)
        {
            let form = Form::at(text, &range);
            self.index
                .citations
                .entry(path)
                .or_default()
                .entry(range.start)
                .or_insert_with(|| (key.to_owned(), form));
        }
    }

    fn work(&mut self, key: &str, text: &str, site: Option<&str>) {
        let target = site
            .and_then(|s| self.location(s))
            .map(|(path, range, _)| (path, range));
        // Use the author's actual formatter. Keep no full copy of a long
        // annotation or of the command stream after the page is built.
        let summary = match text.char_indices().nth(96) {
            Some((end, _)) => format!("{}…", &text[..end]),
            None => text.to_owned(),
        };
        self.index
            .works
            .insert(key.to_owned(), Entry { target, summary });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{Value, json};

    #[test]
    fn a_formatted_note_points_only_to_its_quoted_key() {
        let mut index = Index::default();
        let file = Path::new("main.yu");
        let call = r#"\bib_note("book-1")[Section 3$ frac(1,2) $.20];"#;
        let source = format!("📚{call}:");
        let from = source.find('\\').unwrap();
        let key = source.find("book-1").unwrap();
        let command = format!(
            "enter embed:{from}:{}\ncitation book-1\t\nleave\n",
            from + call.len()
        );
        let err = index.resolve(command, &source, &[]).unwrap_err();
        assert_eq!(
            err.location(file, &source, &[]).unwrap().2,
            key..key + "book-1".len()
        );
    }

    #[test]
    fn short_citations_exclude_the_terminator_and_offer_identifier_keys() {
        let mut index = Index::default();
        let file = Path::new("main.yu");
        for call in [r"\bib:論文;", r"\bib:論文"] {
            let source = format!("本文📚{call}。\\books()");
            let from = source.find('\\').unwrap();
            let to = from + call.len();
            let key = source.find('論').unwrap();
            let target = source.find("\\books").unwrap();
            let command = format!("enter embed:{from}:{to}\ncitation 論文\nleave\n");
            let err = index.resolve(command.clone(), &source, &[]).unwrap_err();
            assert_eq!(
                err.location(file, &source, &[]).unwrap().2,
                key..key + "論文".len()
            );
            let rendered = format!(
                "{command}enter embed:{target}:{}\ncatalogue\nwork 論文\t[1]\tA\nwork 論文-2\t[2]\tB\nleave\n",
                source.len()
            );
            index.resolve(rendered, &source, &[]).unwrap();
            let query = |complete| {
                let reply = index.query(file, key + '論'.len_utf8(), complete).unwrap();
                serde_json::from_str::<Value>(&reply).unwrap()
            };
            assert_eq!(
                query(false),
                json!(["main.yu", {"start":target, "end":source.len()}])
            );
            assert_eq!(
                query(true),
                json!({"before":1, "after":1, "keys":[["論文","A"]]})
            );
        }
    }

    #[test]
    fn all_mentions_use_this_catalogue_even_after_a_missing_key() {
        let mut index = Index::default();
        let file = Path::new("main.yu");
        let text = r#"論\bib("論-📚a")、\bib("論-📚a")\books()"#;
        let target = text.find("\\books").unwrap();
        let mut commands = format!(
            "enter embed:{target}:{}\ncatalogue\nwork 論-📚a\t[1]\tA\nwork 論-📚b\t[2]\tB\nwork 論-📚%{{expr}}\t[3]\tC\nleave\n",
            text.len()
        );
        for (at, item) in text.match_indices(r#"\bib("論-📚a")"#) {
            commands.push_str(&format!(
                "enter embed:{at}:{}\ncitation 論-📚a\nleave\n",
                at + item.len()
            ));
        }
        commands.push_str("citation missing\n");
        assert!(index.resolve(commands.clone(), text, &[]).is_err());
        for (at, _) in text.match_indices('📚') {
            let pos = at + '📚'.len_utf8();
            let query = |complete| {
                serde_json::from_str::<Value>(&index.query(file, pos, complete).unwrap()).unwrap()
            };
            assert_eq!(
                query(false),
                json!(["main.yu",{"start":target,"end":text.len()}])
            );
            assert_eq!(
                query(true),
                json!({"before":4, "after":1,"keys":[["論-📚a","A"], ["論-📚b","B"]]})
            );
            assert!(index.query(file, at + 1, true).is_none());
        }
        assert!(index.query(file, target, true).is_none());
        assert!(index.resolve(commands + "catalogue\n", text, &[]).is_err());
        assert!(index.query(file, text.find('📚').unwrap(), false).is_none());
    }
}
