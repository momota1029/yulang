//! The four delivery options must carry the same initial page and choices.
use super::{Controls, Frame, Outlines, Output, embedded, pack, publish, slot_ids};
use crate::publish::Assets;
use anyhow::Result;
use std::fs;
use yu_core::typeset::html::inputs::{Axis, Choice, Slot};

#[test]
fn only_rendered_tags_identify_slots() {
    let article = concat!(
        "<span data-source='1:2'> data-paper-slot='0'&lt;g data-paper-slot='1'&gt;</span>",
        "<svg><g data-paper-slot='2'><text> data-paper-slot='3'</text></g></svg>",
        "<span data-formula='' class='rhs' data-paper-slot='4'></span>",
    );
    assert!(slot_ids(article).eq(["2", "4"]));
}

fn drawing(text: &str) -> String {
    format!("<g data-paper-slot='0'><text>{text}</text></g>")
}

fn slots(text: &str) -> Vec<Slot> {
    vec![Slot {
        choice: Choice::Read(0, 1, vec![Choice::Leaf(0), Choice::Leaf(1)]),
        variants: vec![None, Some(drawing(text))],
    }]
}

fn article(output: Output<'_>, text: &str) -> Result<String> {
    let mut outlines = Outlines::default();
    let initial = format!(
        "<body>\n<svg data-source='1:2'>{}</svg></body></html>",
        drawing("one")
    );
    let frame = Frame::read(&initial, &mut outlines)?;
    let controls = Controls {
        axes: vec![Axis {
            key: "n".into(),
            label: "枚数".into(),
            low: 1,
            high: 2,
            initial: 1,
            parent: None,
        }],
        slots: slots(text),
        examples: vec![],
    };
    publish(frame, outlines, controls, output)
}

#[test]
fn only_the_selected_files_are_needed() -> Result<()> {
    let packed = pack(&serde_json::to_vec(&slots("two"))?)?;
    for external in [false, true] {
        for lazy in [false, true] {
            let temp = tempfile::tempdir()?;
            let dir = tempfile::tempdir()?;
            let files = Assets {
                temp: temp.path(),
                dir: dir.path(),
            };
            let html = article(
                Output {
                    strip: true,
                    scripts: external.then_some(files),
                    data: lazy.then_some(files),
                },
                "two",
            )?;
            assert!(html.contains(&drawing("one")));
            assert!(!html.contains("data-source="));
            assert_eq!(html.contains("<script>"), !external);
            assert_eq!(html.contains("data-variants="), lazy);
            assert_eq!(html.contains(&packed), !external && !lazy);
            let entries = fs::read_dir(dir.path())?.collect::<std::io::Result<Vec<_>>>()?;
            assert_eq!(entries.len(), usize::from(external) + usize::from(lazy));
            for file in entries {
                let name = file.file_name().into_string().unwrap();
                let script = fs::read_to_string(file.path())?;
                assert!(html.contains(&name));
                if name.starts_with("yumark-choices-") {
                    assert!(lazy);
                    assert_eq!(
                        script,
                        format!("document.currentScript.payload = \"{packed}\";")
                    );
                } else {
                    assert!(external && name.starts_with("yumark-events-"));
                    assert_eq!(script.contains(&packed), !lazy);
                }
            }
        }
    }
    Ok(())
}

fn axis(low: i32, initial: i32, high: i32, parent: Option<usize>) -> Axis {
    Axis {
        low,
        initial,
        high,
        parent,
        key: "n".into(),
        label: "n".into(),
    }
}

fn decode(data: &str) -> Result<serde_json::Value> {
    use base64::{Engine, prelude::BASE64_STANDARD};
    let bytes = BASE64_STANDARD.decode(data)?;
    Ok(serde_json::from_reader(flate2::read::GzDecoder::new(
        &bytes[..],
    ))?)
}

#[test]
fn one_step_clamps_descendants_and_the_tail_reconstructs_every_variant() -> Result<()> {
    use Choice::{Leaf, Read};
    // At n = 4 only the clamped child and grandchild together select #2.
    let child = Read(
        1,
        1,
        vec![
            Leaf(1),
            Leaf(1),
            Leaf(1),
            Read(2, 1, vec![Leaf(1), Leaf(1), Leaf(1), Leaf(2)]),
        ],
    );
    let controls = Controls {
        axes: vec![
            axis(1, 5, 5, None),
            axis(1, 5, 5, Some(0)),
            axis(1, 5, 5, Some(1)),
        ],
        slots: vec![Slot {
            choice: Read(0, 1, vec![Leaf(4), Leaf(0), Leaf(1), child, Leaf(3)]),
            variants: vec![
                Some("example".into()),
                Some("x".repeat(140_000)),
                Some("step".into()),
                None,
                Some("end".into()),
            ],
        }],
        examples: vec![vec![2, 1, 1], vec![2, 1, 1]],
    };
    let group = embedded::encode(&controls)?;
    assert!(group.prime && group.prime_rest);
    let mut first = decode(&group.first)?;
    assert_eq!(
        first[0]["variants"],
        serde_json::json!(["example", [0, 0], "step", null, "end"])
    );
    let remaining = decode(&group.rest[0])?;
    assert_eq!(remaining.as_array().unwrap().len(), 1);
    first[0]["variants"][1] = remaining[0].clone();
    assert_eq!(first, serde_json::to_value(&controls.slots)?);
    let mut large = controls;
    large.slots[0].variants[1] = Some("x".repeat(600_000));
    let group = embedded::encode(&large)?;
    assert!(group.prime && !group.prime_rest && group.rest.len() == 1);
    Ok(())
}

#[test]
fn signed_endpoints_and_unsplit_papers() -> Result<()> {
    let mut controls = Controls {
        axes: vec![
            axis(i32::MIN, i32::MIN, i32::MIN + 1, None),
            axis(i32::MAX - 1, i32::MAX, i32::MAX, None),
        ],
        slots: vec![Slot {
            choice: Choice::Read(
                0,
                i32::MIN,
                vec![
                    Choice::Read(1, i32::MAX - 1, vec![Choice::Leaf(1), Choice::Leaf(0)]),
                    Choice::Leaf(2),
                ],
            ),
            variants: vec![None, Some("lower".into()), Some("higher".into())],
        }],
        ..Controls::default()
    };
    for n in [1, 140_000, 550_000] {
        controls.slots[0].variants[2] = Some("x".repeat(n));
        let group = embedded::encode(&controls)?;
        assert_eq!(group.prime, n < 550_000);
        assert!(group.rest.is_empty());
        assert_eq!(
            decode(&group.first)?,
            serde_json::to_value(&controls.slots)?
        );
    }
    Ok(())
}

#[test]
fn examples_override_distance_and_every_reference_is_used_once() -> Result<()> {
    let mut controls = Controls {
        axes: vec![axis(-7, 0, 7, None)],
        slots: vec![Slot {
            choice: Choice::Read(0, -7, (0..15).map(Choice::Leaf).collect()),
            variants: (-7..=7)
                .map(|n| (n != 0).then(|| format!("{n}{}", "x".repeat(17000))))
                .collect(),
        }],
        examples: vec![vec![2]],
    };
    let group = embedded::encode(&controls)?;
    let mut first = decode(&group.first)?;
    let mut parts = group
        .rest
        .iter()
        .map(|data| decode(data))
        .collect::<Result<Vec<_>>>()?;
    assert_eq!(parts.len(), 2);
    for (n, value) in (-7i32..=7).zip(first[0]["variants"].as_array_mut().unwrap()) {
        if matches!(n, -7 | -1..=2 | 7) {
            assert!(value.is_string() || value.is_null());
        } else {
            let part = usize::from(n.abs() > 4);
            assert_eq!(value[0], part);
            let index = value[1].as_u64().unwrap() as usize;
            *value = parts[part][index].take();
        }
    }
    assert_eq!(first, serde_json::to_value(&controls.slots)?);
    assert!(
        parts
            .iter()
            .all(|p| p.as_array().unwrap().iter().all(|v| v.is_null()))
    );

    // Many links may change the packing decision, never the published data.
    controls.examples = vec![vec![2]; 65];
    let group = embedded::encode(&controls)?;
    assert!(group.rest.is_empty());
    assert_eq!(
        decode(&group.first)?,
        serde_json::to_value(&controls.slots)?
    );
    Ok(())
}
