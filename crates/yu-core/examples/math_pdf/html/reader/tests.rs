//! Check publication and replay through the same serialization boundary as
//! the worker. The reader sees complete vectors, including unchanged fields.
use super::{Reader, publish};
use std::{fs, sync::Arc};

impl Reader {
    fn edit(&mut self, values: &[Arc<str>]) -> Result<Vec<(usize, String)>, String> {
        self.dispatch(values.iter().cloned().map(Some).collect())
    }
}

const TEXT: &str = r#"use std::mark::format::*
use std::mark::typeset::*
use std::mark::article::*
use std::mark::jlreq::*

my label = resource::read "name.txt"
write_japanese(em=12, leading=21, chars=36, lines=31, manuscript::get())

...

ここは\label;。
"#;

fn printed(source: &str, data: &[(&str, &str)], strip: bool) -> Result<(Reader, String), String> {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("page.yu");
    let request = dir.path().join("inputs.json");
    let html = dir.path().join("page.html");
    fs::write(&file, source).unwrap();
    fs::write(&request, serde_json::to_vec(&(strip, data)).unwrap()).unwrap();
    // Adjacent files are not implicit inputs.
    fs::write(dir.path().join("name.txt"), "unexpected local contents").unwrap();
    publish(&file, &request, &html)?;
    let native = fs::read_to_string(&html).unwrap();
    let seed = fs::read_to_string(html.with_extension("json")).unwrap();
    drop(dir);
    let (reader, output) = Reader::open(&seed)?;
    assert_eq!(output, native);
    assert!(!output.contains("unexpected local contents"));
    Ok((reader, output))
}

// Both publication and replay compile a whole manuscript. Match the
// native math_pdf thread, including in unoptimized test builds.
fn on_typesetter_stack(test: fn()) {
    std::thread::Builder::new()
        .stack_size(32 * 1024 * 1024)
        .spawn(test)
        .unwrap()
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
}

#[test]
fn only_declared_data_change_and_each_patch_is_relative_to_print() {
    on_typesetter_stack(|| {
        let (mut paper, original) = printed(TEXT, &[("name.txt", "東京")], true).unwrap();
        assert!(original.contains(">東京</span>"));
        let next = Arc::<str>::from("</span><img src=x> & 猫");
        let changed = paper.edit(std::slice::from_ref(&next)).unwrap();
        assert_eq!(changed.len(), 1);
        let cell = &changed[0].1;
        assert!(cell.contains("&lt;/span&gt;&lt;img src=x&gt; &amp; 猫"));
        assert!(!cell.contains("data-source"));
        assert!(paper.edit(&[]).is_err());
        assert_eq!(changed, paper.dispatch(vec![None]).unwrap());
        assert_eq!(changed, paper.edit(&[next]).unwrap());
        assert!(paper.edit(&["東京".into()]).unwrap().is_empty());
    });
}

#[test]
fn a_name_must_be_bound_and_used_before_publication() {
    on_typesetter_stack(|| {
        let invalid = |inputs: &[(&str, &str)]| printed(TEXT, inputs, false).err().unwrap();
        assert!(invalid(&[("different.txt", "")]).contains("name.txt"));
        assert!(invalid(&[("name.txt", ""), ("other", "")]).contains("did not read"));
        assert!(invalid(&[("name.txt", ""), ("name.txt", "")]).contains("distinct"));
    });
}

#[test]
#[ignore = "requires Yumark fonts"]
fn recompute_the_fraction_and_plot_from_two_resources() {
    on_typesetter_stack(|| {
        const PATH: &str = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../apps/yumark-app/web/paper"
        );
        let source = fs::read_to_string(format!("{PATH}/response.yu")).unwrap();
        let log = fs::read_to_string(format!("{PATH}/requests.txt")).unwrap();
        let (mut reader, _) = printed(
            &source,
            &[("limit.txt", "41\n"), ("requests.txt", &log)],
            false,
        )
        .unwrap();
        let with_cat = format!("{}\nGET /api/猫 took 68 ms", log.trim_end());
        let changed = reader
            .edit(&["50\n".into(), with_cat.clone().into()])
            .unwrap();
        let cells = changed
            .iter()
            .map(|(_, v)| v.as_str())
            .collect::<Vec<_>>()
            .join("\n");
        assert!(cells.contains("猫") && cells.contains(">140</mn>") && cells.contains("=2/4"));
        assert!(cells.contains("data-source="));
        let paths = "GET /api/v2/x-7 took 70 ms\nGET /api/<img> took 60 ms\nGET /api/ took 40 ms\nGET /api/a\tb took 40 ms\nGET /api/a b took 8 ms";
        let changed_paths = reader.dispatch(vec![None, Some(paths.into())]).unwrap();
        let includes = |needle: &str| changed_paths.iter().any(|(_, cell)| cell.contains(needle));
        assert!(includes("=2/2") && includes("=130"));
        assert!(includes("v2/x-7") && includes("&lt;img&gt;") && !includes("<img>"));
        let second = reader.edit(&["42\n".into(), log.clone().into()]).unwrap();
        assert!(second.iter().any(|(_, v)| v.contains("=1/3")));
        assert!(
            reader
                .edit(&["-1".into(), with_cat.clone().into()])
                .unwrap_err()
                .contains("整数")
        );
        assert!(
            reader
                .dispatch(vec![None, None])
                .unwrap_err()
                .contains("整数")
        );
        assert_eq!(
            changed,
            reader.dispatch(vec![Some("50\n".into()), None]).unwrap()
        );
        assert!(
            reader
                .edit(&["41\n".into(), log.into()])
                .unwrap()
                .is_empty()
        );
    });
}
