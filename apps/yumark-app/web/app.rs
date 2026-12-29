//! The native publisher and the Web Worker instantiate the same module.
//! Only the publisher runs the compiler. The Worker resumes its checked
//! application from linear memory, then asks for ordinary UI operations.
#![cfg(target_arch = "wasm32")]

use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use yu_core::wasm_heap::{SnapshotHeap, buffer, exchange};
use yumark_app::{App, screen::Patch};

#[global_allocator]
static HEAP: SnapshotHeap = SnapshotHeap::new();

thread_local! {
    static APP: RefCell<Option<App>> = const { RefCell::new(None) };
}

// The host can only copy bytes into a buffer allocated by this instance.
// Get a fresh address after each call because memory may have grown.
#[unsafe(no_mangle)]
pub extern "C" fn yumark_buffer(len: usize) -> *mut u8 {
    buffer(len)
}

#[unsafe(no_mangle)]
pub extern "C" fn yumark_prepare() -> usize {
    HEAP.prepare(|| exchange(prepare))
}

fn prepare(source: &str) -> Result<String, String> {
    let mut app = App::new(source)?;
    app.discard_syntax_cache();
    let screen = app.screen_json()?;
    APP.set(Some(app));
    Ok(screen)
}

#[derive(Deserialize)]
struct Event<'a> {
    revision: u64,
    #[serde(borrow)]
    id: std::borrow::Cow<'a, str>,
    value: Option<String>,
}

#[derive(Serialize)]
struct Update {
    revision: u64,
    patches: Vec<Patch>,
}

// The checked screen chooses the handler and types. No executable source,
// operation name or untyped argument list is accepted on the event path.
#[unsafe(no_mangle)]
pub extern "C" fn yumark_dispatch() -> usize {
    exchange(|text| {
        let Event {
            revision,
            id,
            value,
        } = serde_json::from_str(text).map_err(|e| e.to_string())?;
        let change = APP.with_borrow_mut(|app| {
            let app = app.as_mut().ok_or("uninitialized app")?;
            match value {
                Some(text) => app.edit(revision, &id, &text),
                None => app.click(revision, &id),
            }
        })?;
        serde_json::to_string(&Update {
            revision: change.revision,
            patches: change.patches,
        })
        .map_err(|e| e.to_string())
    })
}
