"""Add diagnostics to a disposable syntax,pdf build. Never use it for timing."""
from pathlib import Path


def replace(path, needle, replacement):
    text = path.read_text()
    if text.count(needle) != 1:
        raise ValueError((path, needle))
    path.write_text(text.replace(needle, replacement))


core = Path("crates/yu-core")
branch = core / "src/recursive/branch"
with (core / "src/lib.rs").open("a") as lib:
    lib.write("""
pub static SLOT_CLONES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
""")

# Match the five variants in the feature set used here. Keep Clone's
# default clone_from so slice restoration also goes through the counter.
replace(branch / "vm.rs", "#[derive(Clone)]\nenum Slot {", """
impl Clone for Slot {
    fn clone(&self) -> Self {
        crate::SLOT_CLONES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        match self {
            Self::Atom(x) => Self::Atom(x.clone()),
            Self::List(x) => Self::List(x.clone()),
            Self::Closure(x) => Self::Closure(x.clone()),
            Self::Answer(x) => Self::Answer(x.clone()),
            Self::Queue(x) => Self::Queue(x.clone()),
        }
    }
}
enum Slot {""")
replace(core / "examples/math_pdf/main.rs", "        .spawn(run)", """
        .spawn(|| {
            let result = run();
            eprintln!("clones {}", yu_core::SLOT_CLONES.load(std::sync::atomic::Ordering::Relaxed));
            result
        })""")

# Count materialized register versions, including any shared slices.
locals_rs = branch / "vm/handlers/locals.rs"
needle = "if let Some(saved) = watch.saved.upgrade() {"
replace(locals_rs, needle, needle + """
                eprintln!("window {} {}", watch.span.len(), watch.undo.len());""")
