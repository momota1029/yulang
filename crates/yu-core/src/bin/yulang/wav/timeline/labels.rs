//! Validate cue-local visual references without changing the audio clock.
use super::Beat;
use serde::Deserialize;
use serde_json::Value;
use std::collections::BTreeSet;

#[derive(Default)]
pub(super) struct Labels {
    names: BTreeSet<String>,
    references: Vec<String>,
    end: Beat,
    block_has_effect: Option<bool>,
}

impl Labels {
    pub fn apply(&mut self, name: &str, args: &[Value]) -> Result<bool, String> {
        if let Some(nonempty) = &mut self.block_has_effect {
            match name {
                "pulse" | "shake" | "burst" | "ripple" | "hop" | "pop" => *nonempty = true,
                "hit_sound" => return Err("external audio and speech require yulang movie".into()),
                "end_mark" if args.is_empty() && *nonempty => self.block_has_effect = None,
                "end_mark" if !*nonempty => return Err("on or hits needs a hit effect".into()),
                _ => return Err("expected a hit effect or end_mark inside on or hits".into()),
            }
            return Ok(true);
        }
        match (name, args) {
            ("marks", [division, count, Value::Array(entries)]) => {
                let division = positive(division, "marks division")?;
                let count = positive(count, "marks count")?;
                for entry in entries {
                    let (label, start, span, attacks): (&str, u64, u64, Vec<(u64, bool)>) =
                        Deserialize::deserialize(entry).map_err(|_| "invalid mark entry")?;
                    let end = start
                        .checked_add(span)
                        .filter(|&end| span > 0 && end <= count)
                        .ok_or("mark span must be nonempty and fit within its score")?;
                    if attacks.iter().any(|(at, _)| !(start..end).contains(at)) {
                        return Err(format!("attack outside mark {label:?}"));
                    }
                    self.names.insert(nonblank(label)?.to_owned());
                }
                let end = Beat::new(count.into(), division.into());
                if end > self.end {
                    self.end = end;
                }
            }
            ("on" | "hits", [Value::String(label)]) => {
                self.references.push(nonblank(label)?.to_owned());
                self.block_has_effect = Some(false);
            }
            ("orb", [Value::String(label), rgb, y, width, radius, pan, size]) => {
                if <[u8; 3]>::deserialize(rgb).is_err() {
                    return Err("orb needs three RGB integers in 0..255".into());
                }
                for (field, value, range) in [
                    ("y", y, 0..=360),
                    ("halfwidth", width, 1..=320),
                    ("radius", radius, 1..=180),
                ] {
                    if !value.as_u64().is_some_and(|n| range.contains(&n)) {
                        return Err(format!("orb {field} must be an integer in {range:?}"));
                    }
                }
                curve(pan, "pan", -100.0, 100.0)?;
                curve(size, "size", 0.0, 200.0)?;
                self.references.push(nonblank(label)?.to_owned());
            }
            ("end_mark", _) => return Err("end_mark without on or hits".into()),
            ("marks" | "on" | "hits" | "orb", _) => {
                return Err(format!("invalid {name} arguments"));
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    /// References may precede the corresponding marks anywhere in this cue.
    pub fn finish(&mut self, longest: &Beat) -> Result<(), String> {
        let cue = std::mem::take(self);
        if cue.block_has_effect.is_some() {
            return Err("missing end_mark after on or hits".into());
        }
        if let Some(missing) = cue
            .references
            .iter()
            .find(|label| !cue.names.contains(*label))
        {
            let available = if cue.names.is_empty() {
                "none in this cue".to_owned()
            } else {
                cue.names.into_iter().collect::<Vec<_>>().join(", ")
            };
            return Err(format!(
                "unknown label {missing:?}; available labels: {available}"
            ));
        }
        if cue.end > *longest {
            return Err("marks extend beyond the performance".into());
        }
        Ok(())
    }
}

fn positive(value: &Value, name: &str) -> Result<u64, String> {
    value
        .as_u64()
        .filter(|&n| n > 0)
        .ok_or_else(|| format!("{name} must be a positive integer"))
}

fn nonblank(label: &str) -> Result<&str, String> {
    if label.trim().is_empty() {
        return Err("expected a nonblank label".into());
    }
    Ok(label)
}

fn curve(value: &Value, name: &str, min: f64, max: f64) -> Result<(), String> {
    let (duration, levels): (u64, Vec<f64>) =
        Deserialize::deserialize(value).map_err(|_| format!("invalid orb {name} curve"))?;
    if duration == 0 || levels.len() < 2 || !levels.iter().all(|x| (min..=max).contains(x)) {
        return Err(format!(
            "orb {name} needs a positive duration and at least two levels in {min}..{max}"
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn apply(labels: &mut Labels, item: Value) -> Result<bool, String> {
        let args = item.as_array().unwrap();
        labels.apply(args[0].as_str().unwrap(), &args[1..])
    }

    #[test]
    fn forward_and_backward_references_resolve_in_one_cue_only() {
        let mut labels = Labels::default();
        let length = Beat::new(3.into(), 2.into());
        for item in [
            json!(["on", "lead"]),
            json!(["pulse", 115]),
            json!(["end_mark"]),
            json!(["marks", 2, 3, [["lead", 1, 2, [[1, true], [2, false]]]]]),
            json!(["marks", 4, 3, [["bass", 0, 2, []], ["lead", 2, 1, []]]]),
            json!(["hits", "bass"]),
            json!(["shake", 1]),
            json!(["end_mark"]),
            json!([
                "orb",
                "lead",
                [0, 127, 255],
                360,
                320,
                180,
                [1, [-100, 100]],
                [2, [0, 200.0]]
            ]),
        ] {
            assert!(apply(&mut labels, item).unwrap());
        }
        assert!(!apply(&mut labels, json!(["score"])).unwrap());
        labels.finish(&length).unwrap();
        apply(&mut labels, json!(["on", "lead"])).unwrap();
        apply(&mut labels, json!(["shake", 5])).unwrap();
        apply(&mut labels, json!(["end_mark"])).unwrap();
        apply(&mut labels, json!(["marks", 4, 1, [["pad", 0, 1, []]]])).unwrap();
        let err = labels.finish(&length).unwrap_err();
        assert!(err.contains("lead") && err.contains("pad") && !err.contains("bass"));
    }

    #[test]
    fn marks_fit_the_actual_score_including_the_last_attack() {
        let mut labels = Labels::default();
        for item in [
            json!(["marks", 0, 2, []]),
            json!(["marks", 1, 0, []]),
            json!(["marks", 1, 1, [["  ", 0, 1, []]]]),
            json!(["marks", 1, 1, [["a", 0, 0, []]]]),
            json!(["marks", 1, 2, [["a", 1, 2, []]]]),
            json!(["marks", 1, u64::MAX, [["a", u64::MAX, 1, []]]]),
            json!(["marks", 1, 3, [["a", 1, 1, [[0, true]]]]]),
            json!(["marks", 1, 3, [["a", 1, 1, [[2, false]]]]]),
            json!(["marks", 1, 3, [["a", 1, 1, [[1, 0]]]]]),
        ] {
            assert!(apply(&mut labels, item).is_err());
        }
        for length in [Beat::default(), Beat::new(1.into(), 2.into())] {
            apply(
                &mut labels,
                json!(["marks", 3, 2, [["a", 1, 1, [[1, true]]]]]),
            )
            .unwrap();
            apply(&mut labels, json!(["marks", 3, 1, [["b", 0, 1, []]]])).unwrap();
            assert!(labels.finish(&length).unwrap_err().contains("performance"));
        }
    }

    #[test]
    fn blocks_are_nonempty_flat_and_visual_only() {
        for item in [
            json!(["on", "a"]),
            json!(["hits", "a"]),
            json!(["score"]),
            json!(["hold", 1, ""]),
            json!(["end_mark"]),
        ] {
            let mut labels = Labels::default();
            apply(&mut labels, json!(["hits", "b"])).unwrap();
            assert!(apply(&mut labels, item).is_err());
        }
        let mut labels = Labels::default();
        assert!(apply(&mut labels, json!(["on", " "])).is_err());
        assert!(apply(&mut labels, json!(["end_mark"])).is_err());
        apply(&mut labels, json!(["on", "a"])).unwrap();
        assert!(
            apply(&mut labels, json!(["hit_sound", "tap.wav", 60]))
                .unwrap_err()
                .contains("yulang movie")
        );
        apply(&mut labels, json!(["shake", 10])).unwrap();
        assert!(
            labels
                .finish(&Beat::default())
                .unwrap_err()
                .contains("end_mark")
        );
        labels.finish(&Beat::default()).unwrap();
    }

    #[test]
    fn orb_requires_a_known_label_and_well_formed_geometry_and_curves() {
        let orb = json!([
            "orb",
            "melody",
            [0, 127, 255],
            0,
            1,
            1,
            [1, [-100, 100.0]],
            [1, [0, 200]]
        ]);
        let mut labels = Labels::default();
        for (index, invalid) in [
            (1, json!(" ")),
            (2, json!([0, 1, 256])),
            (2, json!([0, 1.0, 2])),
            (3, json!(361)),
            (4, json!(0)),
            (5, json!(181)),
            (6, json!([1, [0, -101]])),
            (6, json!([0, [0, 1]])),
            (7, json!([1, [20]])),
            (7, json!([2, [true, 1]])),
            (7, json!([1, [1, 201]])),
        ] {
            let mut item = orb.clone();
            item[index] = invalid;
            assert!(apply(&mut labels, item).is_err());
        }
        apply(&mut labels, orb).unwrap();
        assert!(
            labels
                .finish(&Beat::default())
                .unwrap_err()
                .contains("melody")
        );
    }
}
