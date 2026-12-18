use yu_core::effect::nominal::syntax::Prelude;

#[global_allocator]
static ALLOC: std::alloc::System = std::alloc::System;

fn main() {
    let lib = Prelude::standard().unwrap();
    let script = lib
        .compile_script("my f (x:int) = x + 1\nf 41".into())
        .unwrap();
    assert_eq!(script.run(&mut Vec::new(), 32).unwrap(), ["42"]);
}
