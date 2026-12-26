//! The four delivery options must carry the same initial page and choices.
use super::{Controls, Frame, Outlines, Output, pack, publish, slot_ids};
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
