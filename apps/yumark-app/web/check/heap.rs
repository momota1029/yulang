//! Compile the actual global allocator with a small stand-alone wasm32
//! workload. Calls from wasmi cross the same freeze boundary as a paper.
#[cfg(not(target_arch = "wasm32"))]
#[test]
#[ignore = "requires rustc with the wasm32-unknown-unknown standard library"]
fn publication_heap() -> anyhow::Result<()> {
    use super::{PROJECT, run};
    use std::{fs, path::Path, process::Command};
    use wasmi::{Engine, Instance, Module, Store};

    let dir = tempfile::tempdir()?;
    let wasm = dir.path().join("slots.wasm");
    run(Command::new("rustc")
        .args([
            "--edition=2024",
            "--crate-type=cdylib",
            "--target=wasm32-unknown-unknown",
            "-O",
        ])
        .arg(Path::new(PROJECT).join("web/check/heap.rs"))
        .arg("-o")
        .arg(&wasm))?;
    let engine = Engine::default();
    let module = Module::new(&engine, &fs::read(wasm)?)?;
    let mut store = Store::new(&engine, ());
    let instance = Instance::new(&mut store, &module, &[])?;
    let load = instance.get_typed_func::<(), ()>(&store, "load")?;
    let edit = instance.get_typed_func::<(), ()>(&store, "edit")?;
    let memory = instance.get_memory(&store, "memory").unwrap();
    load.call(&mut store, ())?;
    for _ in 0..3 {
        edit.call(&mut store, ())?;
    }
    let bytes = memory.data(&store).len();
    for _ in 0..12 {
        edit.call(&mut store, ())?;
    }
    assert_eq!(memory.data(&store).len(), bytes);
    Ok(())
}

#[cfg(target_arch = "wasm32")]
#[path = "../../../../crates/yu-core/examples/math_pdf/publication_heap.rs"]
mod publication_heap;
#[cfg(target_arch = "wasm32")]
#[global_allocator]
static HEAP: publication_heap::Heap = publication_heap::Heap;

#[cfg(target_arch = "wasm32")]
mod probe {
    use std::alloc::{Layout, alloc_zeroed, dealloc, realloc};

    struct Block(*mut u8, Layout, u8);
    impl Block {
        fn new(size: usize, align: usize, value: u8) -> Self {
            let layout = Layout::from_size_align(size, align).unwrap();
            // SAFETY: the layout is nonempty. Each block has one owner,
            // and the new zero-filled allocation is initialized throughout.
            unsafe {
                let p = alloc_zeroed(layout);
                assert!(!p.is_null() && p.addr().is_multiple_of(align));
                let block = Self(p, layout, value);
                block.check(size, 0);
                p.write_bytes(value, size);
                block
            }
        }
        fn check(&self, n: usize, value: u8) {
            assert!(n <= self.1.size());
            // SAFETY: only the initialized prefix of a live block is read.
            let bytes = unsafe { std::slice::from_raw_parts(self.0, n) };
            assert!(bytes.iter().all(|&b| b == value));
        }
        fn resize(&mut self, n: usize) {
            let layout = Layout::from_size_align(n, self.1.align()).unwrap();
            // SAFETY: keep the original alignment, transfer ownership
            // to the new block and check the retained prefix before filling.
            unsafe {
                let p = realloc(self.0, self.1, n);
                assert!(!p.is_null() && p.addr().is_multiple_of(layout.align()));
                let kept = n.min(self.1.size());
                self.0 = p;
                self.1 = layout;
                self.check(kept, self.2);
                p.write_bytes(self.2, n);
            }
        }
    }
    impl Drop for Block {
        fn drop(&mut self) {
            self.check(self.1.size(), self.2);
            // SAFETY: the most recently allocated block is still owned.
            unsafe { dealloc(self.0, self.1) };
        }
    }
    thread_local! {
        static LIVE: std::cell::RefCell<Vec<Block>> = const { std::cell::RefCell::new(Vec::new()) };
    }
    fn blocks() -> Vec<Block> {
        let mut result = Vec::new();
        for bits in 0..=13 {
            for n in (1..=256)
                .step_by(8)
                .chain([256, 257, 511, 512, 513, 1025, 2049, 4095, 4096, 4097, 65537])
            {
                result.push(Block::new(n, 1 << bits, (n % 251 + 1) as u8));
            }
        }
        result
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn load() {
        let before = Block::new(12, 8, 11);
        super::HEAP.prepare(move || {
            drop(before);
            // Rollover, release in non-allocation order, then reuse.
            let mut small: Vec<_> = (0..24000)
                .map(|i| Block::new(5, 4, (i % 251) as u8))
                .collect();
            small.retain(|b| b.2 % 2 == 0);
            small.extend((0..12000).map(|_| Block::new(8, 8, 93)));
            drop(small);
            let mut old = blocks();
            for b in &mut old {
                b.resize(13);
            }
            LIVE.set(blocks());
        });
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn edit() {
        LIVE.with_borrow_mut(|live| {
            for b in &mut *live {
                b.resize(83);
                b.resize(5000);
            }
            *live = blocks();
        });
    }
}
