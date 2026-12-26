//! In-memory typesetting for published articles. Only the publisher
//! calls prepare, where we compile the manuscript and the formula layout
//! program. The reader can replace data, never the checked program.
#![cfg(target_arch = "wasm32")]
// These modules also contain the native PDF and editor entry points.
#[allow(dead_code)]
mod bibliography;
#[allow(dead_code)]
mod fonts;
#[allow(dead_code)]
mod html;
#[allow(dead_code)]
mod measure;
#[allow(dead_code, unused_imports)]
mod origins;
#[allow(dead_code)]
mod outline;
#[allow(dead_code)]
mod panels;
#[allow(dead_code)]
mod scene;
#[allow(dead_code)]
mod texts;

use html::reader::Reader;
use std::{cell::RefCell, sync::Arc};
use yu_core::wasm_heap::{buffer, exchange};
mod publication_heap;

#[global_allocator]
static HEAP: publication_heap::Heap = publication_heap::Heap;

thread_local! {
    static PAPER: RefCell<Option<Reader>> = const { RefCell::new(None) };
}

#[unsafe(no_mangle)]
pub extern "C" fn yumark_buffer(len: usize) -> *mut u8 {
    buffer(len)
}

#[unsafe(no_mangle)]
pub extern "C" fn yumark_prepare() -> usize {
    HEAP.prepare(|| {
        exchange(|text| {
            let (paper, html) = Reader::open(text)?;
            PAPER.set(Some(paper));
            Ok(html)
        })
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn yumark_dispatch() -> usize {
    exchange(|text| {
        let inputs: Vec<Option<Arc<str>>> =
            serde_json::from_str(text).map_err(|e| e.to_string())?;
        let updates =
            PAPER.with_borrow_mut(|p| p.as_mut().ok_or("uninitialized paper")?.dispatch(inputs))?;
        serde_json::to_string(&updates).map_err(|e| e.to_string())
    })
}
