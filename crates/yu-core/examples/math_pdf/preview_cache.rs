//! Build-time initialization for the local preview only. The first editor
//! consumes the compiled example once. A reset always starts from scratch.
use super::{Arc, HashMap, ManuscriptSession, Path, PathBuf, editor};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, Ordering};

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
    PREPARING.store(true, Ordering::Relaxed);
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
    PREPARING.store(false, Ordering::Relaxed);
}

struct PreviewHeap;
static PREPARING: AtomicBool = AtomicBool::new(false);
#[global_allocator]
static HEAP: PreviewHeap = PreviewHeap;

// Wizer serializes linear memory, including stale bytes of temporary
// allocations. Zero those bytes before returning the block to the same
// allocator. Normal workers delegate straight to System.
// SAFETY: allocation and deallocation always use the original System
// layout. No allocation or callback occurs while clearing a live block.
unsafe impl GlobalAlloc for PreviewHeap {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        if PREPARING.load(Ordering::Relaxed) {
            // SAFETY: GlobalAlloc requires the entire block to be valid
            // and exclusively owned by the caller until deallocation.
            unsafe { ptr.write_bytes(0, layout.size()) }
        }
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        if !PREPARING.load(Ordering::Relaxed) {
            return unsafe { System.realloc(ptr, layout, size) };
        }
        // SAFETY: same contract as GlobalAlloc's default realloc.
        // Keep the old block intact on allocation failure.
        unsafe {
            let Ok(next) = Layout::from_size_align(size, layout.align()) else {
                return std::ptr::null_mut();
            };
            let new = System.alloc(next);
            if !new.is_null() {
                ptr.copy_to_nonoverlapping(new, size.min(layout.size()));
                self.dealloc(ptr, layout);
            }
            new
        }
    }
}
