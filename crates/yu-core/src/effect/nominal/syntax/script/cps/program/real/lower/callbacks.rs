//! Resolve strict stages without executing them. Unsaturated calls
//! retain the operand numbers for their prefix. A callback view is a
//! new environment, so conversions still happen at the original stage.
use super::*;
use inputs::{Input, Kind, Path};

impl Builder<'_> {
    pub(super) fn input(&mut self, path: Path) -> Option<Name> {
        let i = self.bind(path)?;
        Some(match self.inputs[i as usize].kind {
            Kind::Value(pos) => Name::Value(pos),
            Kind::Prefix(n) => self.prefix(i, n)?,
            _ => Name::Borrowed(i),
        })
    }

    // Like Body::prefix, import the saved *values* in argument order.
    // The same partial application can be recreated with new operands.
    fn prefix(&mut self, owner: u8, n: u8) -> Option<Name> {
        let callee = Name::Borrowed(self.bind(Path::Callee(owner))?);
        let id = self.target(callee)?;
        if n as usize >= self.p.functions[id as usize].arity {
            return None;
        }
        let mut values = [Name::Empty; 4];
        values[0] = callee;
        for j in 0..n {
            let i = self.bind(Path::Argument(owner, j))?;
            let Kind::Value(pos) = self.inputs[i as usize].kind else {
                return None;
            };
            values[1 + j as usize] = Name::Value(pos);
        }
        let first = self.save(&values[..=n as usize])?;
        Some(Name::Partial(Args {
            first,
            count: n.into(),
        }))
    }

    fn bind(&mut self, path: Path) -> Option<u8> {
        let slot = if let Some(i) = self.inputs.iter().position(|x| x.path == path) {
            i
        } else {
            let i = self.inputs.len();
            if i == inputs::LIMIT {
                return None;
            }
            let value = match path {
                Path::Local(i) => self
                    .traversal
                    .as_ref()?
                    .outer
                    .get(i as usize)?
                    .numeric_view()?,
                Path::Global(i) => self
                    .traversal
                    .as_ref()?
                    .globals
                    .get(i as usize)?
                    .as_ref()?
                    .numeric_view()?,
                _ => path.read(self.p, self.up?, &self.borrowed)?,
            };
            let kind = match value {
                V::Float(_) | V::Small(_) | V::Bit(_) => Kind::Value(self.slot()?),
                V::List(..) if self.traversal.is_some() => Kind::Column(self.slot()?, None),
                V::Width(_, tag) => Kind::Width(*tag),
                V::Struct(..) | V::Record(..) => Kind::Product,
                V::Function(id) | V::Closure(id, _) => Kind::Callable(*id),
                V::Partial(part) => Kind::Prefix(u8::try_from(part.args.len()).ok()?),
                _ => return None,
            };
            self.inputs.push(Input { path, kind });
            self.borrowed.push(value);
            i
        };
        Some(slot as u8)
    }

    pub(super) fn environment(&mut self, id: u32, values: &[Name]) -> Option<Name> {
        let first = self.save(values)?;
        Some(Name::Environment(
            id,
            Args {
                first,
                count: values.len() as u32,
            },
        ))
    }

    pub(super) fn save(&mut self, values: &[Name]) -> Option<u32> {
        let first = self.captures.len();
        if first + values.len() > LIMIT {
            return None;
        }
        self.captures.extend_from_slice(values);
        Some(first as u32)
    }

    pub(super) fn target(&self, mut f: Name) -> Option<u32> {
        if let Name::Partial(args) = f {
            f = self.captures[args.first as usize];
        }
        let id = match f {
            Name::Environment(id, _) => id,
            Name::Borrowed(i) => self.borrowed[i as usize].function()?,
            _ => return None,
        };
        self.eligible(id).then_some(id)
    }

    pub(super) fn call(
        &mut self,
        pc: usize,
        dest: u32,
        mut f: Name,
        args: Args,
        tail: bool,
    ) -> Option<usize> {
        if tail
            && !matches!(self.p.code.get(pc + 1), Some(Instr::Return(Src::Local(i))) if *i == dest)
        {
            return None;
        }
        let id = self.target(f)?;
        let target = &self.p.functions[id as usize];
        let mut locals = [Name::Empty; 5];
        let mut n = 0;
        if let Name::Partial(prefix) = f {
            let first = prefix.first as usize;
            n = prefix.count as usize;
            f = self.captures[first];
            locals[1..1 + n].copy_from_slice(&self.captures[first + 1..first + 1 + n]);
        }
        locals[0] = f;
        let count = n + args.count as usize;
        if count > target.arity || (count != target.arity && self.up.is_none()) {
            return None;
        }
        for (i, &src) in args.slice(self.p).iter().enumerate() {
            locals[n + 1 + i] = match self.read(src)? {
                fields @ Name::Fields(_) if self.traversal.is_some() => fields,
                // Keep the original path through strict calls. Each activation
                // rebinds the captured product and validates any columns read.
                view @ Name::Borrowed(i)
                    if self.traversal.is_some()
                        && matches!(
                            self.inputs[i as usize].kind,
                            Kind::Product | Kind::Column(..)
                        ) =>
                {
                    view
                }
                x => Name::Value(x.index()?),
            };
        }
        let base = self.base + dest as usize;
        self.locals.truncate(base);
        if count < target.arity {
            let first = self.save(&locals[..=count])?;
            self.locals.push(Name::Partial(Args {
                first,
                count: count as u32,
            }));
            return Some(pc + 1);
        }
        self.stack.push((self.base, pc + 1));
        if self.count_calls {
            self.ops.push(Op::Call(tail));
        }
        self.base = base;
        self.locals.extend_from_slice(&locals[..=count]);
        Some(target.pc)
    }

    // A closure may survive a nested return, never the whole block.
    // Only scalar values have positions at control-flow joins.
    pub(super) fn returned_function(&mut self, name: Name) -> Option<usize> {
        self.target(name)?;
        if self
            .branches
            .last()
            .is_some_and(|b| b.depth == self.stack.len())
        {
            return None;
        }
        if self.stack.is_empty() {
            return self.second_stage(name);
        }
        let (parent, next) = self.stack.pop()?;
        self.locals.truncate(self.base);
        self.locals.push(name);
        self.base = parent;
        Some(next)
    }
}
