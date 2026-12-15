//! §9. A rule tries alternatives at the original input cursor. Once
//! one succeeds, a full match never retries a different alternative.
//! Captures are borrowed until the full match commits. See Fresh.Rule.
use std::sync::Arc;

pub(crate) struct Rule {
    pub names: Vec<String>,
    pub alternatives: Vec<Vec<Item>>,
}

pub(crate) struct Item {
    pub atom: Atom,
    pub save: Option<usize>,
    pub repeat: Repeat,
}

pub(crate) enum Atom {
    Token(Arc<str>),
    Word,
    Rest,
    Rule(Arc<Rule>),
}

#[derive(Default, PartialEq)]
pub(crate) enum Repeat {
    #[default]
    One,
    Many,
    Some,
    Optional,
}

impl Rule {
    pub(super) fn whole<'s>(&self, input: &'s str) -> Option<Vec<&'s str>> {
        let (rest, values) = self.prefix(input)?;
        rest.is_empty().then_some(values)
    }

    fn prefix<'s>(&self, input: &'s str) -> Option<(&'s str, Vec<&'s str>)> {
        let mut values = vec![""; self.names.len()];
        // Each successful alternative writes all the same capture keys.
        'choice: for sequence in &self.alternatives {
            let mut rest = input;
            for op in sequence {
                let Some(next) = op.consume(rest) else {
                    continue 'choice;
                };
                if let Some(i) = op.save {
                    values[i] = &rest[..rest.len() - next.len()];
                }
                rest = next;
            }
            return Some((rest, values));
        }
        None
    }
}

impl Item {
    fn consume<'s>(&self, mut s: &'s str) -> Option<&'s str> {
        let mut any = false;
        loop {
            let Some(next) = self.atom.consume(s) else {
                return (any || matches!(self.repeat, Repeat::Many | Repeat::Optional))
                    .then_some(s);
            };
            if matches!(self.repeat, Repeat::One | Repeat::Optional) || next.len() == s.len() {
                return Some(next);
            }
            any = true;
            s = next;
        }
    }
}

pub(crate) fn word_prefix(s: &str) -> &str {
    let rest = s.trim_start_matches(|c: char| c.is_alphanumeric() || c == '_');
    &s[..s.len() - rest.len()]
}

impl Atom {
    fn consume<'s>(&self, s: &'s str) -> Option<&'s str> {
        match self {
            Self::Token(prefix) => s.strip_prefix(prefix.as_ref()),
            Self::Rest => Some(""),
            Self::Word => {
                let prefix = word_prefix(s);
                (!prefix.is_empty()).then_some(&s[prefix.len()..])
            }
            Self::Rule(rule) => rule.prefix(s).map(|x| x.0),
        }
    }
}
