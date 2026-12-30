//! Test the same Wasm library's register execution independently of Playground replay.
use wasm_bindgen::prelude::*;
use yu_core::effect::nominal::syntax::Prelude;

#[wasm_bindgen]
pub fn checked(source: &str) -> String {
    let lib = Prelude::standard().unwrap();
    let program = lib.compile_cps_program_at(source.into(), None).unwrap();
    let (first, cold) = program.evaluate_ssa(65536).unwrap();
    let (second, warm) = program.evaluate_ssa(65536).unwrap();
    assert_eq!(first, second);
    assert_eq!(cold.ssa_plan_builds, 1);
    assert_eq!(warm.ssa_plan_builds, 0);
    assert_eq!(warm.ssa_plan_hits, 1 + cold.ssa_plan_hits);
    assert_eq!(cold.ssa_steps, warm.ssa_steps);
    assert_ne!(warm.ssa_steps, 0);
    assert_eq!(warm.ssa_native_steps, 0);
    String::from_utf8(first).unwrap()
}
