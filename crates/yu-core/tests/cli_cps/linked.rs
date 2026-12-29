//! A source module reuses the checked declaration positions. Exercise
//! selection itself so a fallback cannot hide a missing lexical binding.
use std::path::Path;
use yu_core::effect::nominal::syntax::{
    Prelude,
    script::{Host, RunError, RunTarget, ScriptError},
};

pub(super) fn compare(
    text: &str,
    file: Option<&Path>,
    depth: usize,
) -> (String, Result<(), ScriptError>) {
    compare_host(text, file, depth, Host::Preview, &[])
}

fn compare_host(
    text: &str,
    file: Option<&Path>,
    depth: usize,
    host: Host,
    args: &[String],
) -> (String, Result<(), ScriptError>) {
    let lib = Prelude::standard().unwrap();
    let mut reference = Vec::new();
    let expected = lib
        .run_at(text.into(), file, &mut reference, depth, host, args)
        .map(drop);
    let mut actual = Vec::new();
    let mut selected = false;
    let result = lib
        .run_selected(text.into(), file, false, true, |target| {
            let RunTarget::Registers(p) = target else {
                panic!("missing linked lowering for {text}")
            };
            assert!(!selected);
            selected = true;
            p.run_with_args(&mut actual, depth, host, args)?;
            Ok(Vec::new())
        })
        .map(drop);
    assert!(selected, "{text}: {result:?}");
    assert_eq!(format!("{result:?}"), format!("{expected:?}"), "{text}");
    assert_eq!(actual, reference);
    (String::from_utf8(actual).unwrap(), result)
}

#[test]
fn linked_pattern_publishes_each_result_of_one_initializer() {
    let src = r#"mod coords:
    pub (d,k) = {say "once"; (10,4)}
    my (d,k) = (k,d)
    pub swapped() = (d,k)
use coords::k as terms
say: (coords::d,terms,coords::swapped())"#;
    let (out, result) = compare(src, None, 100);
    result.unwrap();
    assert_eq!(out, "once\n(10, 4, (4, 10))\n");
}

#[test]
fn declarations_reexports_and_local_parameters_keep_their_own_scopes() {
    for (text, expected) in [
        (
            r#"mod a:
    pub x = {say "once"; 42}
    my x=false
mod b:
    pub use a::x as answer
pub use b::answer
say: (answer,b::answer,a::x)"#,
            "once\n(42, 42, 42)\n",
        ),
        (
            r#"mod data:
    pub n = 3
    pub mul x y = n*x*y
    my n = 4
    pub later x = n*x
use data::mul as local
my f mul x=mul x
my n = 12
say: (f (local 2) 5,data::later 10,n)"#,
            "(30, 40, 12)\n",
        ),
        (
            r#"mod a:
    pub k=2
mod b:
    use a::*
    pub x=k*4
say: b::x"#,
            "8\n",
        ),
        (
            r#"mod std:
    pub mod data:
        pub mod list:
            pub not_exported() = 7
say: std::data::list::not_exported()"#,
            "7\n",
        ),
        (
            r#"mod stats:
    my sum xs = xs.fold 0.0 (\x y -> x+y)
    pub mean xs = sum xs / builtin::length xs
say: stats::mean [1.0,2.0,3.0]"#,
            "2.0\n",
        ),
    ] {
        let (output, result) = compare(text, None, 30);
        result.unwrap();
        assert_eq!(output, expected);
    }
}

#[test]
fn a_module_call_observes_the_depth_boundary_and_keeps_earlier_output() {
    let text = r#"mod a:
    pub f n=if n==0: 0 else: n+f(n-1)
say 1
say: a::f 4"#;
    for depth in [1, 4, 5, 6] {
        let (output, result) = compare(text, None, depth);
        if depth < 5 {
            assert!(matches!(result, Err(ScriptError::Runtime(_))));
            assert_eq!(output, "1\n");
        } else {
            result.unwrap();
            assert_eq!(output, "1\n10\n");
        }
    }
    let (output, result) = compare(
        r#"mod a:
    pub x = {say 4; 5}
say: a::x
builtin::abort "stop""#,
        None,
        30,
    );
    assert!(matches!(result, Err(ScriptError::Runtime(_))));
    assert_eq!(output, "4\n5\n");
}

#[test]
fn a_linked_nominal_declaration_stays_on_the_script_before_the_first_write() {
    let lib = Prelude::standard().unwrap();
    let mut out = Vec::new();
    lib.run_selected(
        r#"mod a:
    pub struct point { x:int }
    pub make n = point {x:n,}
say "first"
say: (a::make 6).x"#
            .into(),
        None,
        false,
        true,
        |target| {
            let RunTarget::Script(s, _) = target else {
                panic!("need nominal module identities")
            };
            assert!(out.is_empty());
            s.run_with_host(&mut out, 100, Host::Preview)
        },
    )
    .unwrap();
    assert_eq!(out, b"first\n6\n");
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn a_sibling_module_is_linked_once_from_the_checked_revision() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("main.yu");
    let sibling = dir.path().join("helper.yu");
    std::fs::write(&sibling, r#"pub x = {say "load"; 42}"#).unwrap();
    let mut out = Vec::new();
    let lib = Prelude::standard().unwrap();
    let text = "mod helper;\nsay: helper::x";
    lib.run_selected(text.into(), Some(&file), false, true, |target| {
        let RunTarget::Registers(p) = target else {
            panic!("expected a linked module")
        };
        std::fs::write(&sibling, "pub x = 99").unwrap();
        p.run_to(&mut out, 100)?;
        Ok(vec![])
    })
    .unwrap();
    assert_eq!(out, b"load\n42\n");
    let (next, status) = compare(text, Some(&file), 100);
    status.unwrap();
    assert_eq!(next, "99\n");
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn statistics_module_keeps_numeric_calls_and_private_quadrature_data() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let file =
                Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/statistics-client.yu");
            let (out, result) = compare(
                "mod fit_stats;\nsay (fit_stats::probability 0.0, fit_stats::root 4.0)",
                Some(&file),
                1000,
            );
            result.unwrap();
            assert_eq!(out, "(0.5, 2.0)\n");
            let (out, result) = compare(
                r#"use mod fit_stats::*
my scores = [-2.0,0.0,2.0,5.0]
say (scores.fold 0.0 (\acc x -> acc+probability x))
say (area 5 1.0)"#,
                Some(&file),
                1000,
            );
            result.unwrap();
            assert_eq!(out.lines().count(), 2);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn bundled_programs_preserve_reexports_private_helpers_and_failure_order() {
    let src = r#"use std::stats::{*, mean as avg}
my mean x = x
my compensated xs = 100.0
say: (mean 17,avg [2,3,4],median [4,1,2,3])
say: avg [1.0e16,1.0,-1.0e16,0.0]
say: avg []
say "unreachable""#;
    let (out, result) = compare(src, None, 1000);
    assert!(matches!(result, Err(ScriptError::Runtime(_))));
    assert_eq!(out, "(17, 3.0, 2.5)\n0.25\n");
}

// Use the same stack as the CLI when checking nested library calls
// in an unoptimized build. Only the bytes cross the thread boundary.
fn statistics_output(text: &'static str) -> String {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(move || {
            let (out, result) = compare(text, None, 65536);
            result.unwrap();
            out
        })
        .unwrap()
        .join()
        .unwrap()
}

#[test]
fn bundled_companions_use_their_defining_imports() {
    let out = statistics_output(
        r#"use std::stats::group::*
my mean xs = -1.0
my g = group_by ["b","a","b"] [5,6,1]
say (g.levels,g.sizes,g.mean.values)"#,
    );
    assert_eq!(out, "([b, a], [2, 1], [3.0, 6.0])\n");
}

#[test]
fn a_default_method_resolves_functions_in_the_declaring_header() {
    let out = statistics_output(
        r#"use std::stats::methods::*
my mean xs = 9.0
my xs = [2,3,4]
say (mean xs,xs.mean,xs.median)"#,
    );
    assert_eq!(out, "(9.0, 3.0, 3.0)\n");
}

#[test]
fn a_module_named_args_is_resolved_before_an_implicit_host() {
    let source = r#"mod args:
    pub get() = ["local"]
say: args::get()"#;
    let (out, result) = compare_host(source, None, 100, Host::Native, &["external".into()]);
    result.unwrap();
    assert_eq!(out, "[local]\n");
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn a_sibling_request_uses_the_checked_site_and_the_invocations_host() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("main.yu");
    let sibling = dir.path().join("run.yu");
    let path = dir.path().join("input 例.txt");
    std::fs::write(&path, "外の値").unwrap();
    std::fs::write(
        &sibling,
        format!(r#"pub argv() = std::io::args::get()
pub now() = std::time::clock::now()
pub load() = std::io::file::read_text (std::text::path::of_bytes (std::text::str::to_bytes {path:?}))"#),
    )
    .unwrap();
    let args = ["one two".into(), "--".into()];
    for (method, expected) in [("now().epoch_nanos > 0", "true\n"), ("load()", "外の値\n")] {
        let text = format!("mod run;\nsay (run::argv())\nsay (run::{method})");
        let prefix = "[one two, --]\n";
        let (out, result) = compare_host(&text, Some(&file), 1000, Host::Native, &args);
        result.unwrap();
        assert_eq!(out, format!("{prefix}{expected}"));
        let (out, result) = compare_host(&text, Some(&file), 1000, Host::Preview, &args);
        assert_eq!(out, prefix);
        let Err(ScriptError::Runtime(RunError::Abort(m))) = result else {
            panic!("{result:?}")
        };
        assert!(m.contains("application occurs here"), "{m}");
        if method.starts_with("now") {
            assert!(
                m.contains("line 2, column 13")
                    && m.contains("pub now() = std::time::clock::now()"),
                "{m}"
            );
        }
    }
}

#[test]
fn saving_an_uncalled_function_still_evaluates_every_initializer_once() {
    let lib = Prelude::standard().unwrap();
    let mut out = Vec::new();
    let source = r#"mod a:
    pub unused x = x
    my side = {say "inside"; 2}
say "before"
my later = a::unused
say "after""#;
    lib.run_selected(source.into(), None, false, true, |target| {
        assert!(out.is_empty());
        match target {
            RunTarget::Registers(p) => {
                p.run_to(&mut out, 100)?;
                Ok(vec![])
            }
            RunTarget::Script(s, _) => s.run_with_host(&mut out, 100, Host::Preview),
        }
    })
    .unwrap();
    assert_eq!(out, b"inside\nbefore\nafter\n");
}

#[test]
fn boolean_literals_remain_distinct_from_qualified_values() {
    for (text, expected) in [
        (
            "my true=42\nmy false=3\nsay (true,false,if true: 1 else: 0)",
            "(true, false, 1)\n",
        ),
        (
            r#"mod a:
    pub true = {say "init"; 42}
    pub false = 3
    pub choose x = if true: x else: 3*x
    pub lit = false
say (a::choose 4, a::lit, a::true, a::false)"#,
            "init\n(4, false, 42, 3)\n",
        ),
    ] {
        let (out, result) = compare(text, None, 100);
        result.unwrap();
        assert_eq!(out, expected);
    }
}

#[test]
fn passing_a_partial_function_keeps_the_declarations_it_reads() {
    let source = r#"mod ops:
    my offset = {say "offset"; 3}
    my right a b = if b == 0: a + offset else: left a (b-1)
    my left a b = right (a+1) b
    pub pair n = (left n, right n)
my offset = 100
my stored = ops::pair 7
say "saved""#;
    let (out, result) = compare(source, None, 100);
    result.unwrap();
    assert_eq!(out, "offset\nsaved\n");
}

#[test]
fn two_local_instantiations_cannot_share_one_outer_method() {
    let src = r#"role Measure 'a:
    our a.score: int
impl int: Measure:
    our x.score = x + 2
impl Measure bool:
    our x.score = if x: 4 else: 5
our run () =
    my pick x = x.score
    (pick 1,pick false)
say (run())"#;
    let lib = Prelude::standard().unwrap();
    let mut out = Vec::new();
    lib.run_selected(src.into(), None, false, true, |target| match target {
        RunTarget::Registers(p) => {
            p.run_to(&mut out, 100)?;
            Ok(vec![])
        }
        RunTarget::Script(s, _) => s.run_with_host(&mut out, 100, Host::Preview),
    })
    .unwrap();
    assert_eq!(out, b"(3, 5)\n");
}

#[test]
fn a_control_name_used_only_in_a_sibling_loads_the_junction() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("main.yu");
    std::fs::write(
        dir.path().join("sub.yu"),
        "pub choose xs = if any xs > 2: 1 else: 0",
    )
    .unwrap();
    let text = "mod sub;\nsay (sub::choose [1,2,3],sub::choose [0,1])";
    let (out, result) = compare(text, Some(&file), 100);
    result.unwrap();
    assert_eq!(out, "(1, 0)\n");
}

#[test]
fn unopened_helpers_do_not_demand_a_dictionary_from_an_unrelated_call() {
    let source = r#"role Sample 'a:
    our a.val: int
impl Sample int:
    our x.val = x+1
impl Sample bool:
    our x.val = if x: 12 else: 13
our score x n = x.val+n
our unused x = score x
our wrap x = score x
my a = wrap true
my b = wrap 2
say (b 1,a 2,a 3,b 4)"#;
    let (out, result) = compare(source, None, 100);
    result.unwrap();
    assert_eq!(out, "(4, 14, 15, 7)\n");
}

#[test]
fn a_function_read_as_a_value_keeps_the_forward_mutual_recursion() {
    let source = r#"our left n = if n == 0: 9 else: right (n-1)
our right n = if n == 0: 8 else: left (n-1)
my v = {say "ready"; left}
say (v 3,v 4)"#;
    let (out, result) = compare(source, None, 100);
    result.unwrap();
    assert_eq!(out, "ready\n(8, 9)\n");
}

#[test]
fn unused_local_helpers_do_not_demand_other_method_instances() {
    let source = r#"role Metric 'a:
    our a.score: int
impl Metric int:
    our x.score = x+1
impl Metric bool:
    our x.score = if x: 12 else: 13
our helper x n = x.score+n
our boxed x =
    my unused y = helper y
    my active n = n+x.score
    (helper x,active 3)
my (a,s) = boxed true
my (b,t) = boxed 2
say (b 1,a 2,s,t)"#;
    let (out, result) = compare(source, None, 100);
    result.unwrap();
    assert_eq!(out, "(4, 14, 15, 6)\n");
}

#[test]
fn a_local_function_can_escape_unapplied_with_its_capture() {
    let source = r#"our make n =
    my first x = x+n
    my second x = first (x+1)
    second
my stored = make 2
say "saved""#;
    let (out, result) = compare(source, None, 100);
    result.unwrap();
    assert_eq!(out, "saved\n");
}

#[test]
fn an_unapplied_function_keeps_local_callbacks_in_its_unvisited_body() {
    let source = r#"our cost t =
    my step a i = t*a+i
    (0..<3).fold 1 step
my saved = cost
say 3"#;
    let (out, result) = compare(source, None, 100);
    result.unwrap();
    assert_eq!(out, "3\n");
}

#[test]
fn a_local_group_in_an_unvisited_argument_keeps_its_internal_reads() {
    let source = r#"our cost t =
    my step a i = t*a+i
    my first a i = step a i
    (0..<3).fold 1 first
our ignore f n = n+1
say (ignore cost 4)"#;
    let (out, result) = compare(source, None, 100);
    result.unwrap();
    assert_eq!(out, "5\n");
}

#[test]
fn an_unread_linked_alias_does_not_open_an_unvisited_function() {
    let src = r#"use std::stats::table::{*, delimited as parse}
my saved = parse
my copy = saved
my mark = {say "init"; 4}
my other n = n+mark
say (other 8)"#;
    let (out, result) = compare(src, None, 100);
    result.unwrap();
    assert_eq!(out, "init\n12\n");
}

#[test]
fn a_live_linked_alias_keeps_the_call_and_other_initializers_run_once() {
    let src = r#"use std::stats::table::*
my saved = delimited
my duplicate = {say "once"; delimited}
say: saved "," "a,b\n4,5""#;
    let (out, result) = compare(src, None, 100);
    result.unwrap();
    assert_eq!(out, "once\n[[a, b], [4, 5]]\n");
}

#[test]
fn an_unapplied_numeric_alias_does_not_need_the_records_of_its_unused_body() {
    let src = r#"use std::stats::multivariate::*
my projection = project_pca
my copy = projection
say 1"#;
    let (out, result) = compare(src, None, 100);
    result.unwrap();
    assert_eq!(out, "1\n");
}

#[test]
fn a_forward_read_and_a_later_read_retain_the_same_alias_initializer() {
    let src = r#"use std::stats::*
our ignore f = 12
our before n = ignore copy + n
my f x = x+1
my saved = f
my copy = saved
say (before 1, ignore copy)"#;
    let (out, result) = compare(src, None, 100);
    result.unwrap();
    assert_eq!(out, "(13, 12)\n");
}

#[test]
fn linked_nullfix_names_use_the_same_bindings_as_ordinary_names() {
    for (text, expected) in [
        (
            r#"mod data:
    pub bump x = x+1
my last = data::bump 6
my last = data::bump last
my use_it last = last+1
say: (last, use_it 10)"#,
            "(8, 11)\n",
        ),
        (
            r#"mod box:
    pub last = 7
    pub make x = {score:x, valid:true}
use box::last
my next x = last+x
my redo = box::make (next 1)
my use_it last = (last, next last)
say: (last, next 2, redo.score, use_it 10)"#,
            "(7, 9, 8, (10, 17))\n",
        ),
        (
            r#"mod data:
    pub next = 7
    pub get x = next+x
    pub redo = {value:next, ok:true}
use data::*
say: (next, get 3, redo.value)"#,
            "(7, 10, 7)\n",
        ),
        (
            r#"mod box:
    pub seed = 1
my walk x =
    for i in 1..4:
        if i==2: next
        if i==4: last
        say (i+x)
walk box::seed"#,
            "2\n4\n",
        ),
    ] {
        let (bytes, result) = compare(text, None, 100);
        result.unwrap();
        assert_eq!(bytes, expected);
    }
}
