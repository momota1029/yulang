//! Wizer evaluates the very same checked application used by the desktop
//! host. Each browser receives a fresh instance of this initial frame.
#![cfg(target_arch = "wasm32")]

use serde::Serialize;
use std::cell::RefCell;
use wasm_bindgen::prelude::*;
use yumark_app::{
    App,
    screen::{Node, Patch},
};

thread_local! {
    static APP: RefCell<Result<App, String>> = const { RefCell::new(Err(String::new())) };
}

// Wizer provides the author's bytes from an isolated, read-only module
// at build time. All apps link the exact same code and the runtime no
// longer needs this import after preparation.
// SAFETY: the generated module takes and returns only i32 values.
// Its byte load traps on an out-of-bounds index, never dereferencing
// a pointer into the application's memory.
#[link(wasm_import_module = "yumark")]
unsafe extern "C" {
    safe fn input_len() -> u32;
    safe fn input_byte(index: u32) -> u32;
}

// The initializer cannot call JS. Retain a diagnostic for the packer to
// read after bindgen, before it publishes any HTML.
#[unsafe(export_name = "wizer.initialize")]
pub extern "C" fn prepare() {
    let source: Vec<_> = (0..input_len()).map(|i| input_byte(i) as u8).collect();
    let app = std::str::from_utf8(&source)
        .map_err(|e| e.to_string())
        .and_then(App::new)
        .map(|mut app| {
            app.discard_syntax_cache();
            app
        });
    APP.set(app);
}

#[derive(Serialize)]
struct Initial<'a> {
    revision: u64,
    screen: &'a [Node],
}

#[wasm_bindgen]
pub fn screen() -> Result<String, String> {
    APP.with_borrow(|app| {
        let app = app.as_ref().map_err(String::clone)?;
        serde_json::to_string(&Initial {
            revision: app.revision(),
            screen: app.screen(),
        })
        .map_err(|e| e.to_string())
    })
}

#[derive(Serialize)]
struct Update {
    revision: u64,
    patches: Vec<Patch>,
}

// The author controls the actions, types and payloads in the checked
// screen. The browser supplies only an ID and, for edits, the new text.
#[wasm_bindgen]
pub fn dispatch(revision: u64, id: &str, value: Option<String>) -> Result<String, String> {
    APP.with_borrow_mut(|app| {
        let app = app.as_mut().map_err(|err| err.clone())?;
        let change = match value {
            Some(text) => app.edit(revision, id, &text)?,
            None => app.click(revision, id)?,
        };
        serde_json::to_string(&Update {
            revision: change.revision,
            patches: change.patches,
        })
        .map_err(|e| e.to_string())
    })
}
