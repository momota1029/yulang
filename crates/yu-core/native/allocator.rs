// The executable owns the allocator. Embedders choose their own, and
// WebAssembly builds keep the allocator supplied by their target.
#[cfg(not(target_family = "wasm"))]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;
