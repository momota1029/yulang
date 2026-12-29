//! Executable kernels for the Yulang core calculus.

pub mod effect;
pub mod fatal;
mod inference;
pub mod interval;
pub mod method;
pub mod mono;
pub mod pagination;
pub mod recursive;
#[cfg(feature = "syntax")]
pub mod repl;
pub mod typeset;
#[cfg(target_arch = "wasm32")]
#[doc(hidden)]
pub mod wasm_heap;

// The renderer sources also build in the standalone CLI and Wasm adapters.
#[cfg(all(feature = "syntax", feature = "pdf", not(target_arch = "wasm32")))]
extern crate self as yu_core;
#[cfg(all(feature = "syntax", feature = "pdf", not(target_arch = "wasm32")))]
pub mod yumark;
