use super::*;
use std::cell::Cell;

thread_local! {
    pub(super) static DISABLED: Cell<bool> = const { Cell::new(false) };
    pub(super) static ACCEPTED: Cell<usize> = const { Cell::new(0) };
}

fn compare(src: &str) -> usize {
    let lib = Prelude::standard().unwrap();
    let run = |disabled| {
        DISABLED.set(disabled);
        ACCEPTED.set(0);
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
    ACCEPTED.get()
}

#[test]
fn direct_range_and_list_selection_matches_full_probes() {
    for src in [
        "pub total n = (0..<n).fold 0 (\\s x -> s+x)\nsay: total 4",
        "pub sums n = ((0..<n).fold 0 (\\s x -> s+x),(1..<n).fold 1 (\\s x -> s*x))\nsay: sums 5",
        "pub total x = [1,x,3].fold 0 (\\s x -> s+x)\nsay: total 2",
        "pub total (xs:list int) = xs.map (\\x -> x*2)\nsay: total [1,2]",
    ] {
        assert!(compare(src) > 0, "{src}");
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
