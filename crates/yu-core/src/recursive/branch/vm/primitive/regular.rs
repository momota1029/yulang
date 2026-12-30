//! The search engine yields text, never offsets into a grapheme-indexed
//! Yulang string. Both runners receive the same scalar or list columns.
use super::*;
use regex::{NoExpand, Regex};
use std::borrow::Cow;

// Per execution. Key by the actual pattern, never by the call site or
// the subject. All six operations use the same compilation settings.
// Keep only two small source patterns (including alternating tests).
// Larger patterns and invalid syntax retain the ordinary Regex::new path.
fn compiled<'a>(
    pattern: &str,
    state: Option<&'a mut TextState>,
) -> Result<Cow<'a, Regex>, regex::Error> {
    const CAPACITY: usize = 2;
    let Some(state) = state.filter(|_| pattern.len() <= 4096) else {
        return Regex::new(pattern).map(Cow::Owned);
    };
    let patterns = &mut state.patterns;
    if let Some(i) = patterns.iter().position(|r| r.as_str() == pattern) {
        patterns.swap(0, i);
    } else {
        let regex = Regex::new(pattern)?;
        if patterns.len() == CAPACITY {
            patterns.pop();
        }
        patterns.insert(0, regex);
    }
    Ok(Cow::Borrowed(&patterns[0]))
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) enum Regular {
    Test,
    First,
    All,
    Captures,
    Split,
    Replace,
}

impl Op {
    // Resolution also requires the actual standard module in each front end.
    pub(crate) fn regular(name: &str) -> Option<Self> {
        Some(Self::Regex(match name {
            "regex_is_match" => Regular::Test,
            "regex_find" => Regular::First,
            "regex_find_all" => Regular::All,
            "regex_captures" => Regular::Captures,
            "regex_split" => Regular::Split,
            "regex_replace_all" => Regular::Replace,
            _ => return None,
        }))
    }
}

impl Regular {
    pub(crate) fn lists(self) -> bool {
        matches!(self, Self::All | Self::Captures | Self::Split)
    }

    pub(super) fn signature(self) -> (&'static [Base], &'static [Base]) {
        use Base::{Bool, Int, Str};
        match self {
            Self::Test | Self::First => (&[Str, Str], &[Bool, Str, Bool]),
            Self::Replace => (&[Str, Str, Str], &[Bool, Str]),
            Self::Split | Self::All => (&[Str, Str], &[Str, Str]),
            Self::Captures => (&[Str, Str], &[Str, Str, Int]),
        }
    }

    // The leading flag distinguishes a bad pattern from a failed
    // search. The trailing flag distinguishes an empty match from none.
    pub(super) fn scalar(
        self,
        pattern: &str,
        text: &str,
        replacement: Option<&str>,
        state: Option<&mut TextState>,
        mut put: impl FnMut(usize, Value) -> Option<()>,
    ) -> Option<Value> {
        let mut found = false;
        let (valid, value): (bool, Arc<str>) = match compiled(pattern, state) {
            Err(e) => (false, e.to_string().into()),
            Ok(regex) => (
                true,
                match self {
                    Self::Test => {
                        found = regex.is_match(text);
                        "".into()
                    }
                    Self::First => {
                        let first = regex.find(text);
                        found = first.is_some();
                        first.map_or("", |m| m.as_str()).into()
                    }
                    Self::Replace => regex
                        .replace_all(text, NoExpand(replacement?))
                        .as_ref()
                        .into(),
                    _ => return None,
                },
            ),
        };
        put(1, Value::Text(value))?;
        if self != Self::Replace {
            put(2, Value::Bit(found))?;
        }
        Some(Value::Bit(valid))
    }

    // An empty error column denotes successful compilation. An
    // optional capture has a separate participation bit so that a
    // missing group and a participating empty group cannot collapse.
    pub(crate) fn columns(
        self,
        pattern: &str,
        text: &str,
        state: Option<&mut TextState>,
    ) -> Option<Vec<Vec<Value>>> {
        let mut errors = vec![];
        let mut flags = vec![];
        let values = match compiled(pattern, state) {
            Err(e) => {
                errors.push(Value::Text(e.to_string().into()));
                vec![]
            }
            Ok(regex) => match self {
                Self::All => regex
                    .find_iter(text)
                    .map(|m| Value::Text(m.as_str().into()))
                    .collect(),
                Self::Split => regex.split(text).map(|s| Value::Text(s.into())).collect(),
                Self::Captures => {
                    let mut strings = vec![];
                    if let Some(groups) = regex.captures(text) {
                        for group in groups.iter() {
                            flags.push(Value::Num(u8::from(group.is_some()).into()));
                            strings.push(Value::Text(group.map_or("", |m| m.as_str()).into()));
                        }
                    }
                    strings
                }
                _ => return None,
            },
        };
        let mut result = vec![errors, values];
        if self == Self::Captures {
            result.push(flags);
        }
        Some(result)
    }
}

#[test]
fn capture_columns_distinguish_empty_from_absent() {
    let captures = Regular::Captures;
    let string = |x: &str| Value::Text(x.into());
    let pattern = "(x)?()(?<end>z)";
    assert_eq!(
        captures.columns(pattern, "azz", None).unwrap(),
        [
            vec![],
            vec![string("z"), string(""), string(""), string("z")],
            [1, 0, 1, 1].map(|n| Value::Num(n.into())).to_vec(),
        ],
    );
    assert_eq!(
        captures.columns(pattern, "a", None).unwrap(),
        [vec![], vec![], vec![]]
    );
    let failure = captures.columns("(", "abc", None).unwrap();
    assert!(matches!(&failure[0][..], [Value::Text(s)] if !s.is_empty()));
    assert!(failure[1].is_empty() && failure[2].is_empty());
}

#[test]
fn reuse_only_successfully_compiled_bounded_patterns_in_the_current_execution() {
    let mut state = TextState::default();
    let first = compiled("a+", Some(&mut state)).unwrap().as_str().as_ptr();
    assert!(compiled("b+", Some(&mut state)).unwrap().is_match("bbb"));
    assert_eq!(
        compiled("a+", Some(&mut state)).unwrap().as_str().as_ptr(),
        first
    );
    let error = compiled("(", Some(&mut state)).unwrap_err().to_string();
    assert_eq!(
        error,
        Regex::new(std::hint::black_box("("))
            .unwrap_err()
            .to_string()
    );
    let large = "q".repeat(4097);
    assert!(matches!(
        compiled(&large, Some(&mut state)),
        Ok(Cow::Owned(_))
    ));
    assert_eq!(state.patterns.len(), 2);
    assert!(compiled("c+", Some(&mut state)).unwrap().is_match("ccc"));
    assert_eq!(
        state.patterns.iter().map(Regex::as_str).collect::<Vec<_>>(),
        ["c+", "a+"]
    );
    assert!(TextState::default().patterns.is_empty());
}
