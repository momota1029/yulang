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

    // Attach the source decision to the saturated call, after all
    // actuals have been evaluated. The same site may admit several
    // invocations, in which case runtime entry information decides.
    pub(super) fn mark_edge(&mut self, site: &Node) {
        let next = self.p.code.len();
        // Index by the PC after the call. A forwarded packet already
        // saves this PC, even when the operation arrived in a callback.
        if !self.facts.hosts.is_empty()
            && let Some(location) = self.facts.hosts.get(site)
            && matches!(
                self.p.code.last(),
                Some(Instr::Call { .. } | Instr::Send(..))
            )
        {
            self.sites.insert(site.clone());
            self.p.terminals.sites.insert(next, location.clone());
        }
        if let Some(Instr::Call { edge, .. }) = self.p.code.last_mut() {
            if self.facts.returning.contains(site) {
                *edge = if self.facts.opening.contains(site) {
                    Edge::Dispatch
                } else {
                    Edge::Invoke
                };
            }
            if let Some(targets) = self.facts.targets.get(site) {
                for body in targets {
                    if let Some(&id) = self
                        .dictionaries
                        .definitions
                        .get(body)
                        .or_else(|| self.members.entries.get(body))
                    {
                        self.p.reentries.insert((next, id));
                        *edge = Edge::Conditional;
                    }
                }
            }
            if self.facts.scalar.contains(site) {
                *edge = Edge::Scalar;
            }
        }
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
            Src::Function(id) | Src::Peer(id) => Some(id as usize),
            Src::Local(0) => self.scopes.last().and_then(|s| s.function),
            _ => None,
        };
        self.apply_entry(dst, f, known, receiver, tails, d)
    }

    pub(super) fn apply_entry(
        &mut self,
        dst: u32,
        f: Src,
        known: Option<usize>,
        receiver: Option<Src>,
        tails: &[Node],
        d: usize,
    ) -> Check<Src> {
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
                use super::super::super::facts::Insertion;
                match self.facts.calls.get(tail).copied() {
                    Some(Insertion::Empty) => {
                        let record = self.build(self.top, Product::Record(Vec::new()));
                        call.push(self, dst, record);
                    }
                    Some(plan @ (Insertion::Strict | Insertion::ByValue)) => {
                        let (_, n) = args.next().ok_or_else(|| unsupported(tail))?;
                        if plan == Insertion::ByValue && !immediate(self, &n) {
                            return Err(unsupported(&n));
                        }
                        call.first_actual(self, dst, &n, d)?;
                        for (_, node) in args {
                            call.supply(self, dst, Some(node), d)?;
                        }
                        continue;
                    }
                    Some(Insertion::Mixed) => return Err(unsupported(tail)),
                    _ => (),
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
        let result = if !call.args.is_empty() {
            self.call(dst, call.f, &call.args)
        } else {
            call.f
        };
        if let Some(site) = tails.last() {
            self.mark_edge(site);
        }
        Ok(self.place(dst, result))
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

    // UnitCall.plan after evaluating a strict first argument (or
    // reading an immutable binding). A pattern stage can suspend on
    // either edge. Keep the actual live across any default computation.
    fn first_actual(&mut self, c: &mut Compiler<'_>, dst: u32, n: &Node, d: usize) -> Check<()> {
        if !self.args.is_empty() {
            self.f = c.call(c.top, self.f, &self.args);
            self.args.clear();
        }
        let x = if let Some(r) = product::argument_record(n) {
            c.record(&r, d)?
        } else {
            c.expr(n, d)?
        };
        let scratch = c.top;
        let test = c.project(scratch, x, Projection::IsRecord);
        let insert = c.emit(Instr::Unless(test, 0));
        c.call(dst, self.f, &[x]);
        let done = c.emit(Instr::Jump(0));
        c.patch(insert);
        c.top = scratch;
        let empty = c.build(scratch, Product::Record(Vec::new()));
        let next = c.call(scratch, self.f, &[empty]);
        let value = c.produce(c.top, Instr::Argument(c.top, next, x, true));
        self.f = c.call(dst, next, &[value]);
        c.patch(done);
        self.known = None;
        Ok(())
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
                    let slot = c.top;
                    let fields = c.record_fields(&r, d)?;
                    if self.args.is_empty()
                        && let Src::Function(id) = self.f
                        && let Some(entry) = c.constructor_fields(id, &fields)
                    {
                        let values = fields
                            .iter()
                            .map(|(_, x)| *x)
                            .collect::<SmallVec<[Src; 4]>>();
                        self.f = c.call(dst, Src::Function(entry), &values);
                        self.known = None;
                        return Ok(());
                    }
                    c.build(slot, Product::Record(fields))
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
            matches!(name, "true" | "false")
                || c.names
                    .get(name)
                    .and_then(|xs| xs.last())
                    .is_some_and(Binding::immediate)
        }),
        _ => false,
    }
}
