//! The event loop belongs to the application. Only a running VM on the
//! thread that installed the callback can send a native window request.
use super::{Location, RunError, unavailable};
use std::cell::Cell;

/// Route unhandled native window requests to `handler` while `run` executes.
/// A nested scope temporarily replaces the outer host, including on unwind.
pub fn with_window_host<T>(
    handler: impl FnMut(&str) -> Result<String, String> + 'static,
    run: impl FnOnce() -> T,
) -> T {
    let _scope = Restore(WINDOW.replace(Some(Box::new(handler))));
    run()
}

type Handler = Box<dyn FnMut(&str) -> Result<String, String>>;
thread_local! {
    static WINDOW: Cell<Option<Handler>> = const { Cell::new(None) };
}

struct Restore(Option<Handler>);

impl Drop for Restore {
    fn drop(&mut self) {
        WINDOW.set(self.0.take());
    }
}

pub(super) fn exchange(request: &str, site: Option<&Location>) -> Result<String, RunError> {
    // Keep the active callback out of reach during reentrant evaluation.
    let mut scope = Restore(WINDOW.take());
    let handler = scope
        .0
        .as_mut()
        .ok_or_else(|| unavailable("std::window::host::surface", site))?;
    handler(request).map_err(|message| RunError::Abort(message.into()))
}
