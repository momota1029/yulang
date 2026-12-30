use super::*;
use crate::effect::nominal::syntax::modules::Statements;

// Exercise the ordinary linker and header schedule. Only replace the
// outer release key so that tests need no process-global configuration.
fn restored(source: &str) -> Vec<String> {
    let dir = tempfile::tempdir().unwrap();
    let entry = dir.path().join("main.yu");
    std::fs::write(dir.path().join("child.yu"), source).unwrap();
    let lib = Prelude::standard().unwrap();
    let check = |client: &str| {
        let surface = lib.surface(format!("mod child;\n{client}").into()).unwrap();
        let link = lib
            .link_script(&surface, Some(&entry), false, None, None)
            .unwrap()
            .unwrap();
        let items = Statements::Ready(Link::stream(Some(&link), &surface.root).collect());
        let mut d = lib.driver().unwrap();
        lib.open_roles(&mut d, |_| false).unwrap();
        d.link = Some(&link);
        let mut batch = cache::Functions::isolated(dir.path());
        d.linked_headers(
            &link,
            None,
            &items,
            None,
            HeaderPass::Fresh,
            None,
            Some(&mut batch),
        )
        .unwrap();
        batch
    };
    let first = check("my g x = x\n");
    assert!(first.restored.is_empty());
    cache::Functions::publish(Some(first));
    check("my g x = x+1\nmy h x = g x\n").restored
}

#[test]
fn direct_calls_restore_before_callers_even_in_reversed_source_order() {
    for leaf in ["(x:int) = x+1", "x = x", "x = x+1", "(x:float) = x*x"] {
        let src = format!("pub f x = mid (mid x)\nmy mid x = leaf x\nmy leaf {leaf}\n");
        assert_eq!(
            restored(&src),
            ["mid (mid x)", "leaf x", leaf.split(" = ").nth(1).unwrap()],
            "{src}"
        );
    }
}

#[test]
fn an_unsupported_result_suppresses_transitive_callers_only() {
    let src = "pub outer x = mid x\nmy mid x = first x\nmy first x = x/2\npub keep x = x\n";
    assert_eq!(restored(src), ["x"]);
}

#[test]
fn an_ineligible_scalar_cannot_supply_a_caller_or_its_callers() {
    let src =
        "pub outer x = mid x\nmy mid x = first x\nmy first x = {my z = x; z}\npub keep x = x\n";
    assert_eq!(restored(src), ["x"]);
}

#[test]
fn scalar_calls_keep_separate_destinations_for_identically_typed_helpers() {
    let src = "pub f (x:int) = plus(x) + minus(x)\nmy minus (x:int) = x-1\nmy plus (x:int) = x+1\n";
    assert_eq!(restored(src), ["plus(x) + minus(x)", "x-1", "x+1"]);
}

#[test]
fn recursion_and_its_caller_stay_on_the_normal_schedule() {
    let src = "pub f x = walk x\nmy walk n = if n == 0: 0 else: bump (walk (n-1))\nmy bump (x:int) = x+1\n";
    assert_eq!(restored(src), ["x+1"]);
}

#[test]
fn static_float_arguments_are_restored_alongside_the_call_edges() {
    let src = "pub f (x:float) = twice (square x)\nmy twice y = y+y\nmy square z = z*z\n";
    assert_eq!(restored(src), ["twice (square x)", "y+y", "z*z"]);
}

#[test]
fn product_and_list_ports_survive_a_change_of_client() {
    for body in ["(x,x)", "{z:x,y:1}", "[x]", "[(x,2)]", "[]"] {
        let src = format!("pub f x = {body}\n");
        assert_eq!(restored(&src), [body], "{src}");
    }
    let src = "pub outer x = mid x\nmy mid x = first x\nmy first x = (x,x)\npub keep x = x\n";
    assert_eq!(restored(src), ["mid x", "first x", "(x,x)", "x"]);
}
