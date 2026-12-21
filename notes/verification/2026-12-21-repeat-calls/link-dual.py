"""Build one process with two independent Preludes, compilers and PDF callers."""
from pathlib import Path
import os
import shutil
import subprocess

out = Path(os.environ['OUT']).resolve()
runner = (out / 'instrumented.rs').read_text()
allocator, rest = runner.split('#[path = "tree/crates/yu-core/examples/math_pdf/cli.rs"]')
module = rest.split('fn main() {')[0]
body = runner[runner.index('        let mut out = Vec::new();'):].rsplit('    }\n}', 1)[0]
for side, tree, name in [('baseline', 'old', 'yu_before'), ('candidate', 'tree', 'yu_core')]:
    pdf = out / f'{side}_pdf'
    shutil.copytree(out / tree / 'crates/yu-core/examples/math_pdf', pdf, dirs_exist_ok=True)
    for path in pdf.rglob('*.rs'):
        path.write_text(path.read_text().replace('yu_core::', name + '::'))
    code = f'#[path = "{pdf.name}/cli.rs"]' + module + '''
pub fn run(lib: &Prelude, i: usize, file: &str, path: &Path, source: Arc<str>, dest: String) {
''' + body + '}\n'
    (out / f'{side}.rs').write_text(code.replace('yu_core::', name + '::').replace('env, fs', 'fs'))

(out / 'paired.rs').write_text(allocator + '''
mod baseline;
mod candidate;
fn main() {
    let b = yu_before::effect::nominal::syntax::Prelude::standard().unwrap();
    let t = yu_core::effect::nominal::syntax::Prelude::standard().unwrap();
    let reverse = std::env::var_os("REVERSE").is_some();
    let dir = std::env::var("OUT").unwrap();
    println!("prelude 0 0 0 0");
    for (i, file) in std::env::args().skip(1).enumerate() {
        let path = std::path::Path::new(&file);
        let source: std::sync::Arc<str> = std::fs::read_to_string(path).unwrap().into();
        for new in [reverse, !reverse] {
            if new {
                candidate::run(&t, i, &file, path, source.clone(), dir.clone() + "/t.pdf");
            } else {
                baseline::run(&b, i, &file, path, source.clone(), dir.clone() + "/b.pdf");
            }
        }
    }
}
''')
link = (out / 'link.sh').read_text()
link = link[:link.index('cargo build')] + link[link.index('lib="$CARGO_TARGET_DIR'):]
link = link.replace('for name in yu_core ', 'for name in ').replace(
    '"$OUT/probe.rs"', '"$OUT/paired.rs" --extern yu_before="$OUT/libbase.rlib" --extern yu_core="$OUT/libfinal.rlib"')
subprocess.run(['bash', '-c', link, 'link.sh', 'paired'], check=True)
