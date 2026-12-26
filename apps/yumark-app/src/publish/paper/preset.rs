//! Optional examples supplied by the author. Each key describes a complete
//! draft. Numeric fields retain their original line terminator. Text
//! fields always refer to the exact initial text, never a wildcard.
use crate::publish::wasm::Draft;
use anyhow::{Result, ensure};
use std::collections::HashSet;

#[derive(Default)]
pub(in crate::publish) struct Inputs {
    pub fields: Vec<String>,
    pub presets: Vec<String>,
}

pub(super) fn number(value: &str) -> Option<(&str, &str)> {
    let one = value
        .strip_suffix("\r\n")
        .or_else(|| value.strip_suffix('\n'))
        .unwrap_or(value);
    decimal(one).then(|| (one, &value[one.len()..]))
}

fn decimal(s: &str) -> bool {
    (1..=32).contains(&s.len()) && s.bytes().all(|b| b.is_ascii_digit())
}

impl Inputs {
    pub(super) fn examples(&self, fields: &[(&str, String)]) -> Result<Vec<Draft>> {
        if self.presets.is_empty() {
            return Ok(Vec::new());
        }
        let numeric: Vec<_> = fields.iter().map(|(_, value)| number(value)).collect();
        let count = numeric.iter().flatten().count();
        ensure!(count > 0, "--preset requires at least one numeric input.");
        let mut seen = HashSet::new();
        self.presets
            .iter()
            .map(|spec| {
                ensure!(seen.insert(spec), "Duplicate --preset {spec:?}.");
                let mut digits = spec.split(',');
                let mut draft = Vec::with_capacity(fields.len());
                let mut changed = false;
                for item in &numeric {
                    if let Some((base, ending)) = item {
                        let v = digits.next().unwrap_or_default();
                        ensure!(
                            decimal(v),
                            "--preset {spec:?} needs {count} decimal values in numeric input order."
                        );
                        changed |= v != *base;
                        draft.push(Some(format!("{v}{ending}")));
                    } else {
                        draft.push(None);
                    }
                }
                ensure!(
                    digits.next().is_none(),
                    "--preset {spec:?} needs {count} decimal values in numeric input order."
                );
                ensure!(changed, "--preset {spec:?} repeats the initial values.");
                Ok(draft)
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_numbers_and_unchanged_text() {
        let examples = |cases: &[&str]| {
            Inputs {
                fields: vec![],
                presets: cases.iter().copied().map(str::to_string).collect(),
            }
            .examples(&[
                ("p", "1\r\n".into()),
                ("log", "a\nb\n".into()),
                ("q", "2".into()),
            ])
        };
        assert_eq!(
            examples(&["02,1"]).unwrap(),
            vec![vec![Some("02\r\n".into()), None, Some("1".into())]]
        );
        for bad in ["1,2", "2", "2,3,4", "2,", "2.0,1", "-2,1", "a,1", "2, 1"] {
            assert!(examples(&[bad]).is_err(), "{bad}");
        }
        assert!(examples(&["2,3", "2,3"]).is_err());
    }
}
