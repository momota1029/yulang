"""Enable complete pairs only for the separate, untimed re-solve."""
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p / ".git").exists() for p in (root, *root.parents))
p = root / "crates/yu-core/src/effect/nominal/syntax/script/rows/checkpoint/study.rs"
source = p.read_text()
at = "    if !equality[4] {"
assert source.count(at) == 1
source = source.replace(at, r'''
    if bits(&equality) != 127 {
        assert!(equality[0] && equality[2] && equality[3] && equality[6]);
        assert_eq!(a.reads.len(), b.reads.len());
        for (x,y) in a.reads.iter().zip(&b.reads) {
            assert!(x.body.is_some() && x.body == y.body);
        }
        assert_eq!(a.descriptions.len(), b.descriptions.len());
        for (x,y) in a.descriptions.iter().zip(&b.descriptions) {
            if x != y { eprintln!("detail\tinput\t{x}\t{y}"); }
        }
        if !equality[4] { eprintln!("detail\toutput\t{s:?}\t{t:?}"); }
        if !equality[5] {
            let left = left.as_ref().unwrap();
            let right = right.as_ref().unwrap();
            assert_eq!(left.len(), right.len());
            for (key, x) in left {
                let y = &right[key];
                if x == y {continue;}
                match key.0 {
                    "locals" => {
                        let xs: Vec<String> = postcard::from_bytes(x).unwrap();
                        let ys: Vec<String> = postcard::from_bytes(y).unwrap();
                        assert_eq!(xs.len(), ys.len());
                        for (a, b) in xs.iter().zip(&ys) {
                            if a != b {eprintln!("detail\tlocal\t{a}\t{b}");}
                        }
                    }
                    "arguments" => eprintln!("detail\targuments\t{}\t{}",std::str::from_utf8(x).unwrap(),std::str::from_utf8(y).unwrap()),
                    _ => eprintln!("detail\tother\t{x:?}\t{y:?}"),
                }
            }
        }
    }
''' + at)
p.write_text(source)
