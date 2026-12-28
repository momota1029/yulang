//! §3.1, §6.3. Dictionary slots are local to the function that owns
//! a solved demand. Thunks relay a slot just like any other free variable.
use super::super::super::facts::Promotion;
use super::*;
use crate::effect::nominal::syntax::script::rows::arithmetic::{Operand, Site};

#[derive(Default)]
pub(super) struct Numbers {
    operations: FxHashMap<u32, Src>,
    calls: FxHashMap<u32, Vec<Src>>,
}

impl Compiler<'_> {
    pub(super) fn numbers(&mut self, body: &Node) -> Check<()> {
        let Some(demands) = self.facts.numeric.get(body) else {
            return Ok(());
        };
        if demands.is_empty() {
            return Ok(());
        }
        // Walk only the stages of this definition. A surrounding
        // lambda, even one with the same arity, owns distinct facts.
        let mut first = self.scopes.len() - 1;
        while first > 0
            && let Some(parent) = self.scopes[first - 1].function
            && let Some(next) = self.p.functions[parent].next
            && self.scopes[first].function == Some(next as usize)
        {
            first -= 1;
        }
        let owner = self.capture(Src::Local(0), first);
        let mut slots = Vec::with_capacity(demands.len());
        let mut numbers = Numbers::default();
        for (slot, demand) in demands.iter().enumerate() {
            let mut sources = Vec::with_capacity(demand.inputs.len());
            for input in &demand.inputs {
                sources.push(match *input {
                    Operand::Capture(ref name) => {
                        let Some(&Binding::Bound {
                            src,
                            level,
                            access: Access::Value,
                        }) = self.names.get(name.as_ref()).and_then(|names| names.last())
                        else {
                            continue;
                        };
                        self.capture(src, level)
                    }
                    Operand::Argument(mut i, _) => {
                        // RegisterCalls.stage_input. The index belongs to
                        // the unsplit parameter list of the solved scheme.
                        let mut stage = first;
                        loop {
                            let id = self
                                .scopes
                                .get(stage)
                                .and_then(|s| s.function)
                                .ok_or_else(|| unsupported(body))?;
                            let arity = self.p.functions[id].arity;
                            if i < arity {
                                break self.capture(Src::Local(i as u32 + 1), stage);
                            }
                            i -= arity;
                            stage += 1;
                        }
                    }
                    Operand::Quotient(j) if j < slot => slots[j],
                    _ => return Err(unsupported(body)),
                });
            }
            let inputs = self.args(&sources);
            let id = self.p.widths.len() as u32;
            self.p.widths.push(Width {
                owner,
                inputs,
                lower: demand.lower,
                slot,
                shared: demand.sites.len() > 1,
            });
            let dst = self.top;
            let src = self.produce(dst, Instr::Width(dst, id));
            slots.push(src);
            for &site in &demand.sites {
                match site {
                    Site::Operation(pos) => {
                        numbers.operations.insert(pos, src);
                    }
                    Site::Call(pos, i) | Site::Lexical(pos, i) => {
                        let args = numbers.calls.entry(pos).or_default();
                        if i >= args.len() {
                            args.resize(i + 1, Src::Unit);
                        }
                        args[i] = src;
                    }
                }
            }
        }
        self.scopes.last_mut().unwrap().numbers = Some(Box::new(numbers));
        Ok(())
    }

    pub(super) fn operand_width(
        &mut self,
        x: Src,
        site: &Node,
        pos: u32,
        op: Arithmetic,
    ) -> Check<Src> {
        let comparison = matches!(op, Arithmetic::Eq);
        // RegisterCalls.widen_left. A solved read may be narrower than
        // the shared dictionary, or wider than the selected branch.
        let promotion = match self.facts.numeric_floor(site, pos) {
            Promotion::Fixed(Base::Int) => return Ok(x),
            Promotion::Fixed(b) => Some(Src::Minimum(b)),
            Promotion::Dictionary => Some(self.dictionary_floor(site, pos)?),
            Promotion::Shared => None,
        };
        if let Some(slot) = promotion {
            let dst = self.top;
            return Ok(self.produce(dst, Instr::Widen(dst, x, slot, comparison)));
        }
        let Some((level, slot)) = self
            .scopes
            .iter()
            .enumerate()
            .rev()
            .find_map(|(level, s)| Some((level, *s.numbers.as_ref()?.operations.get(&pos)?)))
        else {
            return Ok(x);
        };
        let slot = self.capture(slot, level);
        let dst = self.top;
        Ok(self.produce(dst, Instr::Widen(dst, x, slot, comparison)))
    }

    // A closed definition can take the dictionary as its entire
    // environment. A lexical value retains its captures and protections.
    pub(super) fn specialize(&mut self, callee: Src, site: &Node) -> Src {
        let pos = u32::from(site.text_range().start());
        let Some((level, mut args)) = self
            .scopes
            .iter()
            .enumerate()
            .rev()
            .find_map(|(level, s)| Some((level, s.numbers.as_ref()?.calls.get(&pos)?.clone())))
        else {
            return callee;
        };
        for x in &mut args {
            *x = self.capture(*x, level);
        }
        let dst = self.top;
        let up = self.args(&args);
        let instruction = match callee {
            Src::Function(id) => Instr::Closure(dst, id, up),
            _ => Instr::SelectWidths(dst, callee, up),
        };
        self.produce(dst, instruction)
    }
}
