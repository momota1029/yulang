//! Paragraph groups retain their own settings when reordered or nested.
//! Keep the tab-separated fields distinct until validating each exception.
use std::sync::Arc;
use yu_core::typeset::pdf::mixed::{English, Hyphenation};

#[derive(Default)]
pub(crate) struct Languages(Vec<Arc<English>>);

impl Languages {
    pub fn push(&mut self, settings: &str) -> Result<(), String> {
        let mut fields = settings.split('\t');
        let tag = fields.next().unwrap();
        let (language, patterns) = tag.split_once(' ').unwrap_or((tag, "auto"));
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
            hyphenation: Some(Hyphenation::new(language, &exceptions)?.with_patterns(patterns)?),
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

// HTML and TeX wrap words themselves. Insert only explicit exceptions,
// locally, and still escape every piece of source text in its destination.
pub(crate) fn encode(
    text: &str,
    english: Option<&English>,
    escape: impl Fn(&str) -> Result<String, String>,
    hyphen: &str,
    wrap: impl Fn(String, bool) -> String,
) -> Result<String, String> {
    let Some(dictionary) = english.and_then(|s| s.hyphenation.as_ref()) else {
        return escape(text);
    };
    let mut words = vec![];
    dictionary.overrides(text, |range, cuts| words.push((range, cuts.to_vec())));
    if words.is_empty() {
        return escape(text);
    }
    let mut at = 0;
    let mut out = String::new();
    for (range, cuts) in words {
        out.push_str(&escape(&text[at..range.start])?);
        let mut from = range.start;
        let mut word = String::new();
        for &cut in &cuts {
            let to = range.start + usize::from(cut);
            word.push_str(&escape(&text[from..to])?);
            word.push_str(hyphen);
            from = to;
        }
        word.push_str(&escape(&text[from..range.end])?);
        out.push_str(&wrap(word, cuts.is_empty()));
        at = range.end;
    }
    out.push_str(&escape(&text[at..])?);
    Ok(out)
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
    fn scoped_patterns_restore_the_previous_dictionary() {
        let mut languages = super::Languages::default();
        let points = |stack: &super::Languages| {
            let mut result = Vec::new();
            let h = stack.current().unwrap().hyphenation.as_ref().unwrap();
            h.points("Gaussian nonempty", |i| result.push(i));
            result
        };
        languages.push("en tex").unwrap();
        assert_eq!(points(&languages), [4]);
        languages.push("en-US ams").unwrap();
        assert_eq!(points(&languages), [5]);
        languages.push("en yumark").unwrap();
        assert_eq!(points(&languages), [5, 12]);
        languages.pop().unwrap();
        assert_eq!(points(&languages), [5]);
        languages.pop().unwrap();
        assert_eq!(points(&languages), [4]);
        assert!(languages.push("en unknown").is_err());
        assert!(languages.push("en tex\tbad word").is_err());
        assert!(languages.push("en ams\tGauss-ian\tGaussian").is_err());
        assert_eq!(points(&languages), [4]);
        languages.pop().unwrap();
        languages.finish().unwrap();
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
