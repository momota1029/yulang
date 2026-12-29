//! Build-time initialization for the local preview only. The first editor
//! consumes the compiled example once. A reset always starts from scratch.
use super::{Arc, HashMap, ManuscriptSession, Path, PathBuf, editor};
use yu_core::wasm_heap::SnapshotHeap;

#[global_allocator]
static HEAP: SnapshotHeap = SnapshotHeap::new();

pub(super) fn take() -> Option<ManuscriptSession> {
    STARTER.take()
}

thread_local! {
    static STARTER: std::cell::Cell<Option<ManuscriptSession>> = const { std::cell::Cell::new(None) };
}

// Wizer runs this once, without host imports, and removes the export.
// Only compile the bundled sources. Fonts, output and user revisions belong
// to the worker, which must still link and check its first actual input.
#[unsafe(export_name = "wizer.initialize")]
pub extern "C" fn prepare_article() {
    HEAP.prepare(compile_example);
}

fn compile_example() {
    macro_rules! file {
        ($book:literal, $name:literal) => {
            (
                PathBuf::from($name),
                Arc::<str>::from(
                    include_str!(concat!("../../../../examples/", $book, "/", $name))
                        .replace("\r\n", "\n")
                        .replace('\r', "\n"),
                ),
            )
        };
    }
    let files = match option_env!("YUMARK_PREVIEW_EXAMPLE") {
        Some("steps") => HashMap::from([file!("yumark_steps", "main.yu")]),
        Some("packages") => HashMap::from([
            file!("yumark_packages", "main.yu"),
            file!("yumark_packages", "method.yu"),
        ]),
        _ => HashMap::from([
            file!("yumark_article", "main.yu"),
            file!("yumark_article", "introduction.yu"),
            file!("yumark_article", "method.yu"),
            file!("yumark_article", "conclusion.yu"),
            file!("yumark_article", "experiment.yu"),
        ]),
    };
    let mut session = editor();
    session
        .compile_with_sources(files[Path::new("main.yu")].clone(), &files, |_| {})
        .expect("bundled manuscript must compile");
    session.discard_syntax_cache();
    drop(files);
    STARTER.set(Some(session));
}
