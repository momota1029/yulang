//! One fresh value or a completed transfer, including specialized
//! multiple-result continuations. Errors propagate before delivery.
use super::*;
use graph::{Block, Def, Next};

impl<const TRACE: bool> Machine<'_, TRACE> {
    #[inline(always)]
    pub(super) fn define(&mut self, dst: u32, def: Def, next: Next) -> Run<()> {
        let value = 'value: {
            match def {
                Def::Copy(x) => self.read(x)?,
                Def::Not(x) => V::Bit(!self.read_bit(x)?),
                Def::Binary(op, x, y) => {
                    if let Some(v) = self.scalar_binary(x, op, y) {
                        break 'value v.expand();
                    }
                    let mut right = self.consume(y)?;
                    let mut left = self.consume(x)?;
                    if matches!(op, Arithmetic::Eq)
                        && let Some(id) = self.comparison(&mut left, &mut right)
                    {
                        let start = self.regs.len();
                        self.regs.extend([V::Unit, left, right]);
                        self.enter(
                            dst,
                            V::Function(id),
                            id,
                            start,
                            self.boundaries,
                            CallMode::default(),
                        )?;
                        return Ok(());
                    }
                    if matches!(op, Arithmetic::Add) {
                        if left.is_list() && right.is_list() {
                            self.append_lists(dst, left, right)?;
                            return Ok(());
                        }
                        if left.text().is_ok() && right.text().is_ok() {
                            self.append_text(dst, left, right)?;
                            return Ok(());
                        }
                    }
                    value::binary(op, left, right)?
                }
                Def::Closure(function, up) => {
                    if matches!(self.p.functions[function as usize].entry, Entry::Reply(_))
                        && let &[x] = up.slice(self.p)
                        && let V::Resume(k) = self.read(x)?
                    {
                        if TRACE {
                            self.report.delayed_resumes += 1;
                        }
                        break 'value V::Suspended(function, k);
                    }
                    let owners = self.lexical_owners();
                    if up.count == 0 && owners.is_empty() {
                        break 'value V::Function(function);
                    }
                    if TRACE {
                        self.report.closures += 1
                    }
                    let captures = self.gather(up)?;
                    V::Closure(
                        function,
                        Rc::new(value::Closure {
                            owners,
                            captures,
                            guard: None,
                        }),
                    )
                }
                Def::SelectWidths(source, slots) => {
                    let mut callee = self.read(source)?;
                    callee.select_widths(self.p, self.gather(slots)?)?;
                    if TRACE {
                        self.report.closures += 1;
                    }
                    callee
                }
                Def::Sibling(leader, id) => self.read(leader)?.sibling(id)?,
                Def::Primitive(op, args, depth) => {
                    // A closed scalar activation counts every dependency,
                    // including otherwise free forwarding functions.
                    if depth != 0
                        && self.calls.last().is_some_and(|r| r.root == SCALAR)
                        && self.depth - self.used < depth as usize
                    {
                        return Err(RuntimeError::Depth);
                    }
                    if TRACE {
                        self.report.calls += 1;
                        self.report.primitives += 1;
                    }
                    if self.native_results(dst, op, args)? {
                        return Ok(());
                    }
                    self.primitive(op, args)?
                }
                Def::Label => {
                    let Some(Mark::Handler { installation, .. }) = self.marks.last() else {
                        return Err(Invalid);
                    };
                    V::Label(*installation)
                }
                Def::Format(x, fmt) => self
                    .read(x)?
                    .display(fmt.map(|i| &self.p.formats[i as usize]))?,
                Def::Width(id) => self.width(&self.p.widths[id as usize])?,
                Def::Widen(x, source, comparison) => {
                    let tag = match self.read(source)? {
                        V::Minimum(Base::Int) => None,
                        V::Minimum(b) => Some(b),
                        V::Width(_, tag) => tag,
                        _ => return Err(Invalid),
                    };
                    let value = self.read(x)?;
                    match (tag, &value) {
                        (Some(b), V::Small(_)) => value.widen(Some(&Shape::Number(b)))?,
                        (Some(b), V::Scalar(v)) if v.kind() != b && v.kind().below(b) => {
                            value.widen(Some(&Shape::Number(b)))?
                        }
                        (
                            Some(Base::Float),
                            V::List(..) | V::Variant(..) | V::Node(_) | V::WideNode(_),
                        ) if comparison => V::CompareReal(Rc::new(value)),
                        _ => value,
                    }
                }
                Def::Cast(x, ty) => self
                    .consume(x)?
                    .widen(Some(&self.p.conversions[ty as usize]))?,
                Def::Build(shape) => {
                    let shape = &self.p.products[shape as usize];
                    if let Product::Tuple(args) = shape
                        && self.tuple_results(dst, *args)?
                    {
                        return Ok(());
                    }
                    self.build(dst, shape)?
                }
                Def::Project(x, projection) => {
                    let key = &self.p.projections[projection as usize];
                    if let Src::Local(i) = x {
                        self.regs[self.base + i as usize].project(key)?
                    } else {
                        self.read(x)?.project(key)?
                    }
                }
                Def::Index(x, i) => {
                    if self.receives(self.pc, dst, 2)
                        && !TRACE
                        && !self.debugging
                        && let Some([a, b]) = self.indexed_pair(x, i)
                    {
                        self.write(dst, V::Small(a));
                        self.regs.push(V::Small(b));
                        self.pc += 1;
                        #[cfg(test)]
                        {
                            self.report.pair_reads += 1;
                        }
                        return Ok(());
                    }
                    match (x, i) {
                        (Src::Local(a), Src::Local(b)) => self.regs[self.base + a as usize].index(
                            &self.regs[self.base + b as usize],
                            &mut self.text_state.positions,
                        )?,
                        _ => self
                            .read(x)?
                            .index(&self.read(i)?, &mut self.text_state.positions)?,
                    }
                }
                Def::Range(x, y, inclusive) => self.read(x)?.range(&self.read(y)?, inclusive)?,
                Def::OpenRange(x, exclude) => self.read(x)?.open_range(exclude)?,
                Def::Load(r) => {
                    let i = self.cell(r)?;
                    // Index replaces the loaded list in the same slot.
                    // Its other operand survives the original write, so
                    // borrow both until the result has been computed.
                    if !TRACE
                        && !self.debugging
                        && let Some(&Block::Bind(
                            out,
                            Def::Index(Src::Local(xs), Src::Local(index)),
                            after_index,
                        )) = self.p.graph.0.get(self.pc)
                        && out == dst
                        && xs == dst
                        && index < dst
                        && let V::List(..) = self.regs[i]
                    {
                        let v = self.regs[i].index(
                            &self.regs[self.base + index as usize],
                            &mut self.text_state.positions,
                        )?;
                        self.pc += 1;
                        #[cfg(test)]
                        {
                            self.report.indexed_loads += 1;
                        }
                        return self.deliver(dst, after_index, v);
                    } else {
                        self.regs[i].clone()
                    }
                }
                Def::Patch(old, x, path) => self.patch(self.read(old)?, self.read(x)?, path)?,
            }
        };
        self.deliver(dst, next, value)
    }
}
