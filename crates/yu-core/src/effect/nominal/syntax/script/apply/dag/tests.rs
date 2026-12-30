use super::*;
use std::cell::Cell;

thread_local! {
    pub(super) static EXECUTE: Cell<bool> = const { Cell::new(false) };
    pub(super) static HITS: Cell<usize> = const { Cell::new(0) };
    pub(super) static EXPANSIONS: Cell<usize> = const { Cell::new(0) };
}

fn doubling(n: usize, typed: bool) -> String {
    let param = if typed { "(x:list int):list int" } else { "x" };
    let mut text = format!("my f0 {param} = x\n");
    for i in 0..n {
        text.push_str(&format!("my f{} {param} = f{i} (f{i} x)\n", i + 1));
    }
    format!("{text}say: f{n} [7]")
}

#[test]
fn each_pure_forwarding_body_is_expanded_once() {
    let lib = Prelude::standard().unwrap();
    for typed in [true, false] {
        for n in [4, 7, 10] {
            HITS.set(0);
            EXPANSIONS.set(0);
            lib.check_at(doubling(n, typed).into(), None, true).unwrap();
            assert_eq!(HITS.get(), n, "n={n}, typed={typed}");
            assert_eq!(EXPANSIONS.get(), n + 1, "n={n}, typed={typed}");
        }
    }
}

// The CLI never executes a summary. Let the regular VM observe its
// projected slots in tests, including after rebinding to a new argument.
fn compare(source: &str) -> usize {
    let lib = Prelude::standard().unwrap();
    let run = |share| {
        EXECUTE.set(share);
        HITS.set(0);
        let (script, types) = lib.inspect_at(source.into(), None).unwrap();
        let mut output = Vec::new();
        script.run(&mut output, 65536).unwrap();
        EXECUTE.set(false);
        (types, output, script.warnings().to_vec())
    };
    let ordinary = run(false);
    assert_eq!(HITS.get(), 0);
    assert_eq!(ordinary, run(true), "{source}");
    HITS.get()
}

#[test]
fn projections_use_the_current_arguments_and_layout() {
    for source in [
        "my flip p = (p.1,p.0)\nmy twice x = flip (flip x)\nsay: (twice (1,2),twice (3,4))",
        "my flip (p:(int,int)):(int,int) = (p.1,p.0)\nsay: (flip (1,2),flip (3,4))",
        "my keep x = x\nsay: (keep 1,keep \"a\",keep 4,keep \"b\")",
        "my turn x y = (y,x,y)\nmy via x y = turn(y,x)\nsay: (via 1 2,via 3 4)",
        "my take x y = y\nmy last p = take p.0 p.1\nsay: (last (5,2),last (3,9))",
        "my forward (x:list int):list int = x\nsay: (forward [1],forward [2,3])",
        "my keep x = x\nmy z = 1+2\nsay: (keep 1,keep z,keep 4,keep z)",
        "my pair x = (x,x)\nsay: (pair [7],pair [8,9])",
    ] {
        assert!(compare(source) > 0, "{source}");
    }
}

#[test]
fn conversions_computations_and_mutations_keep_ordinary_expansion() {
    for source in [
        "my widen (p:(int,int)):(float,int) = p\nsay: (widen (1,2),widen (3,4))",
        "my tell x = { say x; x }\nsay: (tell 1,tell 2)",
        "my fresh x = {my $y=x; &y=$y+1; $y}\nsay: (fresh 1,fresh 2)",
        "my as_array (x:array int) = x\nsay: (as_array [2],as_array [3])",
        "my get x = x[0]\nsay: (get [2],get [4])",
    ] {
        assert_eq!(compare(source), 0, "{source}");
    }
}

#[test]
fn too_deep_reenters_the_original_body_at_the_same_site() {
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(|| {
            let lib = Prelude::standard().unwrap();
            let mut text = String::from("my f0 (x:list int) = x\n");
            for i in 0..bindings::CALL_LIMIT {
                text.push_str(&format!("my f{} (x:list int) = f{i} x\n", i + 1));
            }
            let last = bindings::CALL_LIMIT;
            let good = format!("{text}say: f{} [1]", last - 1);
            lib.check_at(good.clone().into(), None, false).unwrap();
            let bad = format!("{good}\nsay: f{last} [2]");
            let expected = lib.compile_script(bad.clone().into()).err().unwrap();
            let found = lib.check_at(bad.into(), None, false).unwrap_err();
            assert_eq!(found, expected);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn empty_lists_do_not_inherit_a_previous_layout() {
    let source = "my pair x = (x,x)\nsay: (pair [1],pair [],pair [3],pair [])";
    assert!(compare(source) > 0);
}

#[test]
fn a_duplicated_product_is_not_flattened_without_a_bound() {
    let lib = Prelude::standard().unwrap();
    HITS.set(0);
    EXPANSIONS.set(0);
    let mut s = String::from("my f0 x = x\n");
    for i in 0..7 {
        s.push_str(&format!("my f{} x = (f{i} x,f{i} x)\n", i + 1));
    }
    s.push_str("say: (f7 1).0.0.0.0.0.0.0");
    lib.check_at(s.into(), None, false).unwrap();
    assert!(HITS.get() > 0);
    assert!(EXPANSIONS.get() > 8);
}

#[test]
fn a_discarded_argument_is_still_pinned_on_the_second_call() {
    let lib = Prelude::standard().unwrap();
    let source = "my discard (xs:list int) y = y
my via xs y = discard xs y
my a = [1]
my b = [2]
say: (via a [5],via b [6])
my c:list float = b
say c";
    let expected = lib.compile_script(source.into()).err().unwrap();
    assert_eq!(&source[expected.range.clone()], "b");
    for types in [false, true] {
        let found = lib.check_at(source.into(), None, types).unwrap_err();
        assert_eq!(found, expected);
    }
}
