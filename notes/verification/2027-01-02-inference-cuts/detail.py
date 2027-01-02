"""Add verbose output to the separate, untimed audit only."""
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve(strict=True)
assert not any((p/".git").exists() for p in (root,*root.parents))
p = root/"crates/yu-core/src/effect/nominal/syntax/script/rows/checkpoint/study.rs"
s = p.read_text()
at = "    if !equality[4] {"
assert s.count(at) == 1
p.write_text(s.replace(at, r'''
    if now.captures && bits(&equality) != 127 {
        // Inputs have to agree in the same order, including the syntax key.
        assert_eq!(a.reads.len(), b.reads.len());
        for (x, y) in a.reads.iter().zip(&b.reads) {
            assert!(x.body.is_some() && x.body == y.body);
            if x.description != y.description {
                eprintln!("detail\tinput\t{}\t{}", x.description.as_ref().unwrap(), y.description.as_ref().unwrap());
            }
        }
        if !equality[4] {
            eprintln!("detail\toutput\t{s:?}\t{t:?}");
        }
        if !equality[5] {
            let left = left.as_ref().unwrap();
            let right = right.unwrap();
            assert_eq!(left.len(), right.len());
            for (key, x) in left {
                let y = &right[key];
                if x == y { continue; }
                match key.0 {
                    "locals" => {
                        let xs: Vec<String> = postcard::from_bytes(&x).unwrap();
                        let ys: Vec<String> = postcard::from_bytes(y).unwrap();
                        assert_eq!(xs.len(), ys.len());
                        for (a, b) in xs.iter().zip(&ys) {
                            if a != b { eprintln!("detail\tlocal\t{a}\t{b}"); }
                        }
                    }
                    "arguments" => eprintln!("detail\targuments\t{}\t{}", std::str::from_utf8(&x).unwrap(), std::str::from_utf8(y).unwrap()),
                    table => eprintln!("detail\t{table}\t{x:?}\t{y:?}"),
                }
            }
        }
    }
''' + at))
