use super::*;
use std::cell::Cell;

thread_local! {
    pub(super) static CONSUMED: Cell<usize> = const { Cell::new(0) };
    pub(super) static RESTARTED: Cell<usize> = const { Cell::new(0) };
    pub(super) static DISABLED: Cell<bool> = const { Cell::new(false) };
    pub(super) static ACCEPTED: Cell<usize> = const { Cell::new(0) };
    pub(super) static OPEN: Cell<usize> = const { Cell::new(0) };
    pub(super) static ALIGNED: Cell<usize> = const { Cell::new(0) };
    pub(super) static READS: Cell<usize> = const { Cell::new(0) };
}

fn compare(src: &str) -> bool {
    let lib = Prelude::standard().unwrap();
    let run = |disabled| {
        DISABLED.set(disabled);
        ACCEPTED.set(0);
        OPEN.set(0);
        READS.set(0);
        ALIGNED.set(0);
        let checked = lib.check_at(src.into(), None, true);
        let executed = lib.inspect_at(src.into(), None).map(|(s, types)| {
            let mut out = Vec::new();
            let result = s.run(&mut out, 1024);
            (types, out, format!("{result:?}"))
        });
        (checked, executed)
    };
    let expected = run(true);
    let got = run(false);
    assert_eq!(got, expected, "{src}");
    got.0.is_ok() && got.1.is_ok()
}

#[test]
fn a_free_formal_keeps_its_dictionary_and_a_delayed_record_its_receiver() {
    assert!(compare("pub over xs = xs.map: \\n -> n+1\nsay: over [3,4]"));
    assert!(OPEN.get() > 0);
    assert!(compare(
        "my get p=p.x\nmy wrap p=get p\nsay: wrap {x:3,y:true}"
    ));
    assert!(READS.get() > 0);
}

#[test]
fn a_supplied_list_through_an_inequality_retains_companion_priority() {
    let mut aligned = 0;
    for src in [
        "my id a = a\npub go v = (id [v,1]).map: \\n -> n+1\nsay: go 3",
        "pub go b = (if b: [2] else: [3]).map: \\n -> n+1\nsay: go true",
    ] {
        assert!(compare(src), "{src}");
        aligned += ALIGNED.get();
    }
    assert!(aligned > 0, "missing aligned receiver");
}

#[test]
fn direct_range_and_list_selection_matches_full_probes() {
    for src in [
        "pub total n = (0..<n).fold 0 (\\s x -> s+x)\nsay: total 4",
        "pub sums n = ((0..<n).fold 0 (\\s x -> s+x),(1..<n).fold 1 (\\s x -> s*x))\nsay: sums 5",
        "pub total x = [1,x,3].fold 0 (\\s x -> s+x)\nsay: total 2",
        "pub total (xs:list int) = xs.map (\\x -> x*2)\nsay: total [1,2]",
    ] {
        assert!(compare(src) && ACCEPTED.get() > 0, "{src}");
    }
}

#[test]
fn open_or_overridden_receivers_and_rejections_match_the_probe() {
    for src in [
        "pub main xs = xs.fold 0 (\\a x -> a+x)\nsay: main [2,3]",
        "pub bad n = (0..<n).fold 0 (\\s x -> s+true)",
        "pub bad n = (0..<n).fold 0 (\\s x -> (x,s))\nsay: bad 2",
        "pub bad n = (0..<n).fold false (\\s x -> s+x)",
        "pub bad x = [1,x,3].fold 3 (\\s y -> s.no_method y)",
        "pub f n = (0..<n).fold 0 (\\s x -> s+x)\nmy fail:bool = f 3",
        "struct packet {fold:int}\npub get (x:packet) = x.fold\nsay: get (packet {fold:4})",
        "pub f xs = xs.fold 2 (\\s x -> s+x)\nsay: f {fold: \\a g -> g a 4,}",
        "pub f n xs = ((0..<n).fold 0 (\\s x -> s+x),xs.fold 1 (\\s x -> s*x))\nsay: f 3 [1,2]",
    ] {
        compare(src);
    }
}

#[test]
fn a_consumed_declaration_can_publish_without_recollection() {
    CONSUMED.take();
    RESTARTED.take();
    assert!(compare(
        r#"pub total n = (0..<n).fold 0 (\s x -> s+x)
say: total 6"#
    ));
    assert!(CONSUMED.take() > 0);
    assert_eq!(RESTARTED.take(), 0);
}

#[test]
fn a_failed_trial_recollects_the_declaration_and_keeps_the_diagnostic() {
    let lib = Prelude::standard().unwrap();
    let src = r#"my id x = x
pub bad n = (0..<n).fold 0 (\s x -> if id x:s else:1)"#;
    let check = |disabled| {
        DISABLED.set(disabled);
        CONSUMED.take();
        RESTARTED.take();
        lib.check_at(src.into(), None, true).unwrap_err()
    };
    let expected = check(true);
    assert_eq!(check(false), expected);
    assert_eq!(RESTARTED.take(), 1);
    assert_eq!(CONSUMED.take(), 1);
}

#[test]
fn a_missing_sibling_field_prevents_consumption() {
    CONSUMED.take();
    RESTARTED.take();
    assert!(!compare(
        r#"pub bad n = (true.no_such_member, (0..<n).fold 0 (\s x -> if x:s else:1))"#
    ));
    assert_eq!(CONSUMED.take(), 0);
    assert_eq!(RESTARTED.take(), 0);
}

#[test]
fn a_sibling_can_supply_a_previously_open_receiver_without_recollection() {
    RESTARTED.take();
    assert!(compare(
        r#"pub both n = ((0..<n).fold [1] (\s x -> s)).fold 0 (\s x -> s+x)
say: both 2"#
    ));
    assert_eq!(RESTARTED.take(), 0);
}
