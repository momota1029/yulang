"""Count lexical operations on a disposable tree, with timing disabled."""
from pathlib import Path
import re

core = Path("crates/yu-core")
flow = core / "src/effect/nominal/syntax/script/flow.rs"
main = core / "examples/math_pdf/main.rs"
lib = core / "src/lib.rs"


def replace(path, old, new):
    s = path.read_text()
    assert s.count(old) == 1, old
    path.write_text(s.replace(old, new))


with lib.open("a") as f:
    f.write("""
pub static LEX: [[std::sync::atomic::AtomicUsize; 18]; 8] =
    [const { [const { std::sync::atomic::AtomicUsize::new(0) }; 18] }; 8];
pub(crate) fn record_lex(op: usize, n: usize) {
    LEX[op][n.min(17)].fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}
""")

header = "pub(super) struct Env {"
fields = flow.read_text().split(header, 1)[1].split("\n}", 1)[0].splitlines()[1:]
names = [re.search(r"(\w+): ", line)[1] for line in fields]
replace(flow, "#[derive(Clone, Default)]\n" + header, "#[derive(Default)]\n" + header)
replace(flow, "impl Env {", """impl Clone for Env {
    fn clone(&self) -> Self {
        crate::record_lex(3, self.names.len());
        Self {
""" + "".join(f"            {key}: self.{key}.clone(),\n" for key in names) + """
        }
    }
}
impl Env {""")
replace(flow, "        self.names.extend(local.names);", """        crate::record_lex(4, self.names.len());
        crate::record_lex(5, local.names.len());
        self.names.extend(local.names);""")
replace(flow, "        local.or_else(|| self.peers.as_ref()?.get(name))", """        crate::record_lex(usize::from(local.is_some()), self.names.len());
        crate::record_lex(6, self.names.capacity());
        local.or_else(|| self.peers.as_ref()?.get(name))""")
replace(flow, "        self.names.insert(name, x);", """        static SIZE: std::sync::Once = std::sync::Once::new();
        SIZE.call_once(|| eprintln!("Env {} Data {} pair {}", size_of::<Env>(), size_of::<Data>(), size_of::<(String, Data)>()));
        crate::record_lex(2, self.names.len());
        if self.names.insert(name, x).is_some() {
            crate::record_lex(7, self.names.len());
        }""")
replace(main, ".spawn(run)", """.spawn(|| {
            let result = run();
            for row in &yu_core::LEX { eprintln!("lex {:?}", row); }
            result
        })""")
