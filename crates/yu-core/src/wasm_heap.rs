//! Build-time snapshots of a Wasm instance also record dead allocations.
//! Zero them while preparing the image, before returning them to System.
//! This reduces the compressed image size. Treat the whole image as public.
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, Ordering};

/// Installed explicitly by the single-threaded Wasm publishers.
/// Outside preparation, all operations delegate to the system allocator.
#[derive(Default)]
pub struct SnapshotHeap(AtomicBool);

impl SnapshotHeap {
    pub const fn new() -> Self {
        Self(AtomicBool::new(false))
    }

    pub fn prepare<T>(&self, f: impl FnOnce() -> T) -> T {
        let outer = self.0.swap(true, Ordering::Relaxed);
        let result = f();
        self.0.store(outer, Ordering::Relaxed);
        result
    }
}

// SAFETY: allocation and deallocation always use the original System
// layout. No allocation or callback occurs while clearing a live block.
unsafe impl GlobalAlloc for SnapshotHeap {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        if self.0.load(Ordering::Relaxed) {
            // SAFETY: GlobalAlloc requires the entire block to be valid
            // and exclusively owned by the caller until deallocation.
            unsafe { ptr.write_bytes(0, layout.size()) }
        }
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        if !self.0.load(Ordering::Relaxed) {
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

// A raw pointer is valid only until the next call or memory growth.
// Keep all storage Rust-owned and turn failed requests into data.
#[cfg(feature = "syntax")]
thread_local! {
    static BUFFER: std::cell::RefCell<Vec<u8>> = const { std::cell::RefCell::new(Vec::new()) };
}

#[cfg(feature = "syntax")]
pub fn buffer(len: usize) -> *mut u8 {
    BUFFER.with_borrow_mut(|bytes| {
        bytes.resize(len, 0);
        bytes.as_mut_ptr()
    })
}

#[cfg(feature = "syntax")]
pub fn exchange(run: impl FnOnce(&str) -> Result<String, String>) -> usize {
    BUFFER.with_borrow_mut(|bytes| {
        let reply = std::str::from_utf8(bytes)
            .map_err(|e| e.to_string())
            .and_then(run);
        *bytes = match reply {
            Ok(text) => text.into_bytes(),
            Err(error) => serde_json::to_vec(&serde_json::json!({ "error": error })).unwrap(),
        };
        bytes.len()
    })
}
