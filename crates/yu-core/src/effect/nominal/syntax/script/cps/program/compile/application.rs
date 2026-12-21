//! Evaluate actuals in source order, then pass the named record first.
//! A completed pattern stage may itself run effects or choose the next
//! function. Only a statically known stage can batch its arguments.
use super::*;
use crate::effect::nominal::syntax::script::{apply::Arguments, product};
use smallvec::SmallVec;

impl Compiler<'_> {
    pub(super) fn apply(&mut self, dst: u32, f: Src, tails: &[Node], d: usize) -> Check<Src> {
        self.apply_with(dst, f, None, tails, d)
    }

    pub(super) fn apply_with(
        &mut self,
        dst: u32,
        f: Src,
        receiver: Option<Src>,
        tails: &[Node],
        d: usize,
    ) -> Check<Src> {
        let known = match f {
            Src::Function(id) => Some(id as usize),
            Src::Local(0) => self.scopes.last().and_then(|s| s.function),
            _ => None,
        };
        let mut call = Call {
            f,
            known,
            args: SmallVec::new(),
        };
        if let Some(x) = receiver {
            call.push(self, dst, x);
        }
        for tail in tails {
            if tail.kind() != K::CallTail {
                for node in expr::arguments(tail)? {
                    call.supply(self, dst, Some(node), d)?;
                }
                continue;
            }
            let written = Arguments::read(tail)?;
            let mut args = written.items.into_iter();
            if written.named_end != 0 {
                let mut fields = Vec::new();
                let mut buffered = Vec::new();
                for (key, node) in args.by_ref().take(written.named_end) {
                    if let Some(name) = key {
                        self.fields.insert(name.clone());
                        let actual = self.expr(&node, d)?;
                        fields.push((Some(Arc::from(name)), actual));
                    } else if self.facts.buffered.get(&node) == Some(&true) {
                        buffered.push(Buffered::Deferred(node));
                    } else {
                        let delayed = call
                            .domain(&self.p, 1 + buffered.len())
                            .is_some_and(|x| x.delayed);
                        let actual = if delayed {
                            self.thunk(&node, d)?
                        } else {
                            self.expr(&node, d)?
                        };
                        buffered.push(Buffered::Value(actual));
                    }
                }
                // The record must not overwrite a buffered positional value.
                let scratch = self.top;
                let record = self.build(scratch, Product::Record(fields));
                call.push(self, scratch, record);
                for value in buffered {
                    match value {
                        Buffered::Deferred(node) => call.supply(self, scratch, Some(node), d)?,
                        Buffered::Value(x) => call.push(self, scratch, x),
                    }
                }
            } else {
                if self.facts.calls.get(tail) == Some(&true) {
                    let record = self.build(self.top, Product::Record(Vec::new()));
                    call.push(self, dst, record);
                }
                if args.len() == 0 {
                    acts::empty_call(tail)?;
                    call.supply(self, dst, None, d)?;
                }
            }
            for (_, node) in args {
                call.supply(self, dst, Some(node), d)?;
            }
        }
        if !call.args.is_empty() {
            return Ok(self.call(dst, call.f, &call.args));
        }
        Ok(self.place(dst, call.f))
    }
}

enum Buffered {
    Value(Src),
    Deferred(Node),
}

struct Call {
    f: Src,
    known: Option<usize>,
    args: SmallVec<[Src; 4]>,
}

struct Domain {
    delayed: bool,
    record: bool,
}

impl Call {
    fn domain(&self, p: &Program, offset: usize) -> Option<Domain> {
        if matches!(
            self.f,
            Src::Shot(_) | Src::CapturedShot(_) | Src::Operation(_) | Src::Constructor(_)
        ) {
            return Some(Domain {
                delayed: false,
                record: false,
            });
        }
        let mut i = self.args.len() + offset;
        let mut f = &p.functions[self.known?];
        while i >= f.arity {
            i -= f.arity;
            f = &p.functions[f.next? as usize];
        }
        Some(Domain {
            delayed: f.delayed & (1 << i) != 0,
            record: f.records & (1 << i) != 0,
        })
    }

    fn push(&mut self, c: &mut Compiler<'_>, dst: u32, x: Src) {
        self.args.push(x);
        let fun = self.known.map(|i| &c.p.functions[i]);
        if self.args.len() == fun.map_or(1, |f| f.arity) {
            self.known = fun.and_then(|f| f.next).map(|i| i as usize);
            self.f = c.call(dst, self.f, &self.args);
            self.args.clear();
        }
    }

    fn supply(
        &mut self,
        c: &mut Compiler<'_>,
        dst: u32,
        node: Option<Node>,
        d: usize,
    ) -> Check<()> {
        let x = if let Some(domain) = self.domain(&c.p, 0) {
            match node {
                Some(n) if domain.delayed => c.thunk(&n, d)?,
                None if domain.delayed => c.defer(d, |_| Ok(Src::Unit))?,
                Some(n)
                    if domain.record
                        && let Some(r) = product::argument_record(&n) =>
                {
                    c.record(&r, d)?
                }
                Some(n) => {
                    let slot = c.top;
                    let x = c.expr(&n, d)?;
                    if let Some(site) = n
                        .parent()
                        .filter(|p| matches!(p.kind(), K::MlArgument | K::ColonApplicationTail))
                    {
                        c.convert(&site, slot, x)?
                    } else {
                        x
                    }
                }
                None => Src::Unit,
            }
        } else {
            // An indirect call may select either a strict or a computing
            // arrow. Choose at runtime, before the actual's effects.
            let slot = c.top;
            let (value, ready) = match node {
                None => (Src::Unit, true),
                Some(n) if immediate(c, &n) => (c.expr(&n, d)?, true),
                Some(n) => (c.thunk(&n, d)?, false),
            };
            c.produce(slot, Instr::Argument(slot, self.f, value, ready))
        };
        self.push(c, dst, x);
        Ok(())
    }
}

// Only immutable values can be passed without a suspended computation.
fn immediate(c: &Compiler<'_>, n: &Node) -> bool {
    if n.kind() != K::OperatorChain {
        return false;
    }
    let Some(head) = n.first_child().filter(|x| x.next_sibling().is_none()) else {
        return false;
    };
    match head.kind() {
        K::IntegerLiteral | K::FloatLiteral => true,
        K::IdentifierExpression => plain_identifier(&head).is_some_and(|name| {
            c.names
                .get(name)
                .and_then(|xs| xs.last())
                .map_or(matches!(name, "true" | "false"), |b| {
                    matches!(b.access, Access::Value) && !matches!(b.src, Src::Global(_))
                })
        }),
        _ => false,
    }
}
