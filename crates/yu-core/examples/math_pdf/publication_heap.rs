//! Storage for a single precomputed paper in a private wasm32 instance.
//! The general allocator keeps headers even for released blocks. During
//! checking there can be millions of them. Group small objects by size
//! so we can drop all of their free-list links before taking the image.
//! After that, the retained slots live as long as the Worker. Their
//! replacements and all temporary objects use the ordinary allocator.
use std::{
    alloc::{GlobalAlloc, Layout, System},
    ptr::{self, null_mut},
    sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, AtomicUsize, Ordering::Relaxed},
};

#[cfg(any(not(target_arch = "wasm32"), target_feature = "atomics"))]
compile_error!("the publication heap requires an unshared wasm32 memory");

const PAGE: usize = 4096;
const PAGES: usize = 16;
const CAPACITY: usize = PAGES * PAGE;
const CHUNK: Layout = match Layout::from_size_align(CAPACITY, PAGE) {
    Ok(layout) => layout,
    Err(_) => panic!("invalid chunk layout"),
};
const MAX: usize = PAGE;
// 8, 16, ... 256, then 512, 1024, 2048, 4096.
const CLASSES: usize = 32 + 4;

// Each page belongs entirely to a pool or entirely to System. Pages
// handed to the pools are never returned during the instance lifetime.
// 128 KiB cover all 4 GiB of wasm32 linear memory.
static OWNED: [AtomicU32; 32768] = [const { AtomicU32::new(0) }; 32768];
static POOLS: [Slots; CLASSES] = [const { Slots::new() }; CLASSES];
static RECORDING: AtomicBool = AtomicBool::new(false);

fn pooled(p: *mut u8) -> bool {
    let page = p.addr() / PAGE;
    OWNED[page / 32].load(Relaxed) & (1 << (page % 32)) != 0
}

fn size(layout: Layout) -> usize {
    let len = layout.size().max(layout.align());
    if len <= 256 {
        len.next_multiple_of(layout.align().max(8))
    } else {
        len.next_power_of_two()
    }
}

fn slots(size: usize) -> &'static Slots {
    let index = if size <= 256 {
        size / 8 - 1
    } else {
        32 + (size.trailing_zeros() - 9) as usize
    };
    &POOLS[index]
}

struct Slots {
    head: AtomicPtr<u8>,
    next: AtomicPtr<u8>,
    count: AtomicUsize,
}

impl Slots {
    const fn new() -> Self {
        Self {
            head: AtomicPtr::new(null_mut()),
            next: AtomicPtr::new(null_mut()),
            count: AtomicUsize::new(0),
        }
    }

    fn pop(&self) -> *mut u8 {
        let p = self.head.load(Relaxed);
        if !p.is_null() {
            // SAFETY: only released, pointer-aligned slots enter this
            // list. Every slot is at least one wasm32 word.
            unsafe {
                let link = p.cast::<*mut u8>();
                self.head.store(link.read(), Relaxed);
                link.write(null_mut());
            }
        }
        p
    }

    fn take(&self, bytes: usize) -> *mut u8 {
        let p = self.pop();
        if !p.is_null() {
            return p;
        }
        if self.count.load(Relaxed) == 0 {
            // SAFETY: CHUNK is nonempty and page aligned. The system
            // allocator does not recurse through the global allocator.
            let p = unsafe { System.alloc_zeroed(CHUNK) };
            if p.is_null() {
                return p;
            }
            let start = p.addr() / PAGE;
            for page in start..start + PAGES {
                OWNED[page / 32].fetch_or(1 << (page % 32), Relaxed);
            }
            self.next.store(p, Relaxed);
            self.count.store(CAPACITY / bytes, Relaxed);
        }
        let p = self.next.load(Relaxed);
        // SAFETY: the positive count proves that this slot is in the
        // current chunk. The slot size is a multiple of its requested alignment.
        self.next.store(unsafe { p.add(bytes) }, Relaxed);
        self.count.fetch_sub(1, Relaxed);
        p
    }
}

// The only prepare call runs in the publisher. A panic traps the
// instance, which the publisher discards without taking a snapshot.
pub struct Heap;

impl Heap {
    pub fn prepare<T>(&self, run: impl FnOnce() -> T) -> T {
        assert!(!RECORDING.swap(true, Relaxed));
        let result = run();
        RECORDING.store(false, Relaxed);
        for class in &POOLS {
            while !class.pop().is_null() {}
            class.count.store(0, Relaxed);
            class.next.store(null_mut(), Relaxed);
        }
        result
    }
}

// SAFETY: called only by single-threaded Wasm, without imports. Slab
// operations are non-reentrant. Each returned slot has the requested
// size and alignment. All system allocations use their original layouts.
unsafe impl GlobalAlloc for Heap {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if RECORDING.load(Relaxed) && layout.size().max(layout.align()) <= MAX {
            let bytes = size(layout);
            slots(bytes).take(bytes)
        } else {
            unsafe { System.alloc(layout) }
        }
    }

    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        unsafe {
            let pool = pooled(p);
            if RECORDING.load(Relaxed) {
                // The released allocation belongs exclusively to us.
                p.write_bytes(0, layout.size());
                if pool {
                    let head = &slots(size(layout)).head;
                    p.cast::<*mut u8>().write(head.swap(p, Relaxed));
                }
            }
            // A retained slot never belongs to System individually.
            if !pool {
                System.dealloc(p, layout);
            }
        }
    }

    unsafe fn realloc(&self, p: *mut u8, layout: Layout, n: usize) -> *mut u8 {
        if !RECORDING.load(Relaxed) && !pooled(p) {
            return unsafe { System.realloc(p, layout, n) };
        }
        // A frozen object may grow. Its successor has ordinary, reusable
        // storage. On failure the original allocation is untouched.
        let Ok(next) = Layout::from_size_align(n, layout.align()) else {
            return null_mut();
        };
        unsafe {
            let new = self.alloc(next);
            if !new.is_null() {
                ptr::copy_nonoverlapping(p, new, n.min(layout.size()));
                self.dealloc(p, layout);
            }
            new
        }
    }
}
