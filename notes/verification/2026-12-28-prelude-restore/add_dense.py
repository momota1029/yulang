from pathlib import Path
import sys
p=Path('src/main.rs')
s=Path(__file__).with_name('probe.rs').read_text()
s=s.replace('mod direct;', 'mod direct;\nmod dense;')
s=s.replace('    ("room", room::restore),', '    ("dense", dense::restore),')
s=s.replace('    let items: Vec<_>', '    let compact = args.next().unwrap();\n    let items: Vec<_>')
s=s.replace('            (file, text, image)', '''            let dense = fs::read(Path::new(&compact).join(format!("{key}.cst"))).unwrap();
            (file, text, image, dense)''')
s=s.replace('let restore = |f: Read|', 'let restore = |v: &str, f: Read|')
s=s.replace('|(_, s, b)| f(s, b)', '|(_, s, b, d)| f(s, if v == "dense" { d } else { b })')
s=s.replace('(name, text, bytes)', '(name, text, bytes, d)')
s=s.replace('f(text, bytes)', 'f(text, if *v == "dense" { d } else { bytes })')
s=s.replace('black_box(restore(f))','black_box(restore(v, f))')
s=s.replace('black_box(restore(*f))','black_box(restore(&mode, *f))')
s=s.replace('mod room;','')
p.write_text(s)
packed = (Path(sys.argv[1]) / 'crates/yu-core/src/effect/nominal/syntax/prelude/packed.rs').read_text()
reader = packed[packed.index('pub(super) fn restore'):packed.index('#[cfg(test)]\nmod encode;')]
Path('src/dense.rs').write_text('#[inline(never)]\n' + reader.rstrip() + '\n')
