//! Paragraph groups retain their own settings when reordered or nested.
//! Keep the tab-separated fields distinct until validating each exception.
use std::sync::Arc;
use yu_core::typeset::pdf::mixed::{English, Hyphenation};

#[derive(Default)]
pub(crate) struct Languages(Vec<Arc<English>>);

impl Languages {
    pub fn push(&mut self, settings: &str) -> Result<(), String> {
        let mut fields = settings.split('\t');
        let language = fields.next().unwrap();
        let mut exceptions = String::new();
        for word in fields {
            if word.is_empty() || word.contains(char::is_whitespace) {
                return Err("expected one word per hyphenation exception".into());
            }
            if !exceptions.is_empty() {
                exceptions.push(' ');
            }
            exceptions.push_str(word);
        }
        self.0.push(Arc::new(English {
            hyphenation: Some(Hyphenation::new(language, &exceptions)?),
        }));
        Ok(())
    }

    pub fn current(&self) -> Option<&Arc<English>> {
        self.0.last()
    }

    pub fn pop(&mut self) -> Result<(), String> {
        self.0.pop().ok_or("unmatched end of language group")?;
        Ok(())
    }

    pub fn finish(self) -> Result<(), String> {
        if !self.0.is_empty() {
            return Err("unclosed language group".into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::super::Scene;

    #[test]
    fn nested_groups_restore_their_dictionary_without_changing_text_or_alignment() {
        let (_, paragraphs) = Scene::flow(
            concat!(
                "language-start en\tYu-Mark\nparagraph\ntext YuMark\n",
                "language-start en-US\tYumark\nblock left 2 0\nparagraph\ntext YuMark\n",
                "language-end\nparagraph\ntext YuMark\nlanguage-end\nparagraph\ntext YuMark"
            ),
            &[],
            0,
        )
        .unwrap();
        let breaks = |i: usize| {
            let p = &paragraphs[i];
            let mut points = vec![];
            p.english
                .as_ref()
                .unwrap()
                .hyphenation
                .as_ref()
                .unwrap()
                .points(p.plain_text(), |i| points.push(i));
            points
        };
        assert_eq!(breaks(0), [2]);
        assert!(breaks(1).is_empty());
        assert_eq!(breaks(2), [2]);
        assert!(paragraphs[3].english.is_none());
        assert!(paragraphs.iter().all(|p| p.plain_text() == "YuMark"));
        assert!(paragraphs[1].block.align == super::super::Alignment::Left);
    }

    #[test]
    fn language_fields_never_split_one_exception_into_two_words() {
        for bad in ["en\t", "en\tone two", "en\ta-b\tAb", "en\tx--y", "de"] {
            let input = format!("language-start {bad}\nlanguage-end");
            assert!(Scene::flow(&input, &[], 0).is_err(), "{bad:?}");
        }
        assert!(Scene::flow("language-end", &[], 0).is_err());
        assert!(Scene::flow("language-start en", &[], 0).is_err());
    }
}
