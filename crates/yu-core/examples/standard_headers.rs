//! Generate checked headers using the target's own native compiler.
#[cfg(not(target_family = "wasm"))]
fn main() -> Result<(), String> {
    use yu_core::effect::nominal::syntax::Prelude;
    let path = std::env::args_os()
        .nth(1)
        .ok_or("missing header output path")?;
    let bytes = std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(Prelude::standard_headers)
        .map_err(|e| e.to_string())?
        .join()
        .expect("standard headers")?;
    std::fs::write(path, bytes).map_err(|e| e.to_string())
}

#[cfg(target_family = "wasm")]
fn main() {}
