//! Only a debug compilation owns this side table. It is never part of
//! a cached executable or a source-language value.
use super::*;
use rustc_hash::FxHashMap;

pub struct DebugProgram {
    pub(super) program: Program,
    pub(super) symbols: Symbols,
}

impl DebugProgram {
    pub(in super::super) fn compile(
        lib: &Prelude,
        root: &Node,
        source: Source<'_>,
        facts: &Facts,
        catalog: Option<&Catalog>,
    ) -> Check<Self> {
        let mut symbols = Symbols::default();
        let program = compile::script(lib, root, source, facts, catalog, Some(&mut symbols))?;
        Ok(Self { program, symbols })
    }

    /// Byte offsets in the entry revision, including untaken branches.
    pub fn locations(&self) -> impl Iterator<Item = usize> + '_ {
        self.symbols.points.values().map(|p| p.offset)
    }
}

#[derive(Default)]
pub(super) struct Symbols {
    pub points: FxHashMap<usize, Point>,
    // Return PC -> enclosing statement, even across out-of-line bodies.
    pub callers: FxHashMap<usize, usize>,
    pub functions: FxHashMap<usize, String>,
    // Existing closure-conversion paths only. Inspecting a variable
    // must never add an extra capture to the running program.
    pub environments: FxHashMap<usize, (Option<usize>, Vec<Src>)>,
    pub spellings: FxHashMap<String, String>,
    // Each statement shares the prefix in scope at its predecessor.
    pub locals: Vec<Local>,
    pub active: Vec<usize>,
}

impl Symbols {
    pub fn capture(&self, function: usize, distance: usize, mut src: Src) -> Option<Src> {
        let (parent, captures) = self.environments.get(&function)?;
        if distance > 1 {
            src = self.capture((*parent)?, distance - 1, src)?;
        }
        let index = captures.iter().position(|&x| x == src)?;
        Some(Src::Up(index as u32))
    }

    pub fn function(&mut self, id: u32, name: &str) {
        let name = self.spellings.get(name).map_or(name, String::as_str);
        self.functions.insert(id as usize, name.to_owned());
    }
}

pub(super) struct Point {
    pub offset: usize,
    pub function: Option<usize>,
    pub level: usize,
    pub bindings: Option<usize>,
}

pub(super) struct Local {
    pub name: String,
    pub level: usize,
    pub source: Option<Src>,
    pub previous: Option<usize>,
}
