//! Borrow the live register windows only for the duration of a stop.
//! Merely crossing a statement never clones or displays any values.
use super::super::debug::{DebugProgram, Point, Symbols};
use super::*;
use std::collections::BTreeMap;

mod values;
pub use values::DebugValue;

impl DebugProgram {
    /// Run once with the preview host. The callback can suspend execution
    /// by blocking, or end it by returning false. A periodic None lets the
    /// client interrupt long stretches without source locations.
    pub fn run(
        &self,
        out: &mut impl std::io::Write,
        depth: usize,
        args: &[String],
        mut visit: impl FnMut(Option<DebugStop<'_, '_>>) -> bool,
    ) -> Result<(), RunError> {
        let mut invocation = terminal::Invocation::new(out, Host::Preview, args);
        let mut ticks = 0u16;
        let result = execute_with::<false>(
            &self.program,
            depth,
            &mut Report::default(),
            Some(&mut invocation),
            true,
            |machine| {
                ticks += 1;
                if matches!(machine.p.code[machine.pc], Instr::Jump(next) if next == machine.pc + 1)
                    && let Some(point) = self.symbols.points.get(&machine.pc)
                {
                    ticks = 0;
                    return visit(Some(DebugStop {
                        machine,
                        symbols: &self.symbols,
                        point,
                    }));
                }
                if ticks == 1024 {
                    ticks = 0;
                    return visit(None);
                }
                true
            },
        );
        invocation.finish(result)
    }
}

pub struct DebugStop<'a, 'm> {
    machine: &'a Machine<'m, false>,
    symbols: &'a Symbols,
    point: &'a Point,
}

impl<'a, 'm> DebugStop<'a, 'm> {
    pub fn offset(&self) -> usize {
        self.point.offset
    }

    pub fn depth(&self) -> usize {
        self.machine.calls.len()
    }

    pub fn frames(&self) -> Vec<DebugFrame<'a, 'm>> {
        let machine = self.machine;
        let symbols = self.symbols;
        let mut base = machine.base;
        let mut frames = vec![DebugFrame {
            machine,
            symbols,
            point: self.point,
            base,
            end: machine.regs.len(),
        }];
        for caller in machine.calls.iter().rev() {
            let end = base;
            base -= caller.width as usize;
            if let Some(pc) = symbols.callers.get(&caller.pc) {
                frames.push(DebugFrame {
                    machine,
                    symbols,
                    point: &symbols.points[pc],
                    base,
                    end,
                });
            }
        }
        frames
    }
}

pub struct DebugFrame<'a, 'm> {
    machine: &'a Machine<'m, false>,
    symbols: &'a Symbols,
    point: &'a Point,
    base: usize,
    end: usize,
}

impl<'a> DebugFrame<'a, '_> {
    pub fn name(&self) -> &str {
        match self.point.function {
            None => "<script>",
            Some(id) => self
                .symbols
                .functions
                .get(&id)
                .map_or("<lambda>", String::as_str),
        }
    }

    pub fn offset(&self) -> usize {
        self.point.offset
    }

    /// Text-only view for consumers that do not expand values.
    pub fn variables(&self) -> BTreeMap<&str, String> {
        self.bindings()
            .into_iter()
            .map(|(name, value)| (name, value.preview()))
            .collect()
    }

    /// Innermost binding wins. Never read a caller slot from a callee,
    /// an unpublished global or a register beyond this frame.
    pub fn bindings(&self) -> BTreeMap<&'a str, DebugValue<'a>> {
        let mut vars = BTreeMap::new();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut cursor = self.point.bindings;
        while let Some(index) = cursor {
            let local = &self.symbols.locals[index];
            cursor = local.previous;
            let name = local.name.as_str();
            if !seen.insert(name) || name.starts_with('@') {
                continue;
            }
            let Some(mut value) = self.resolve(local) else {
                continue;
            };
            if let V::Reference(id) = value {
                let Ok(index) = self.machine.state_position(id) else {
                    continue;
                };
                value = self.machine.regs[index].clone();
            }
            if matches!(value, V::Function(_) | V::Closure(..)) {
                continue;
            }
            vars.insert(name, DebugValue::new(value));
        }
        vars
    }

    fn resolve(&self, local: &super::super::debug::Local) -> Option<V> {
        let src = local.source?;
        match src {
            Src::Local(_) if local.level < self.point.level => {
                let Src::Up(index) = self.symbols.capture(
                    self.point.function?,
                    self.point.level - local.level,
                    src,
                )?
                else {
                    return None;
                };
                let V::Closure(_, closure) = self.machine.regs.get(self.base)? else {
                    return None;
                };
                closure.captures.get(index as usize).cloned()
            }
            Src::Local(i)
                if local.level != self.point.level || self.base + i as usize >= self.end =>
            {
                None
            }
            Src::Local(_)
            | Src::Global(_)
            | Src::Small(_)
            | Src::Bit(_)
            | Src::Unit
            | Src::Const(_) => self.machine.read_at(self.base, src).ok(),
            _ => None,
        }
    }
}
