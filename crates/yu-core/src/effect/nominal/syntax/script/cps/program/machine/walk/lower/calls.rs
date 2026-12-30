//! Resolve strictly applied functions and non-escaping partials at the
//! traversal boundary. The values carried around a back edge may vary;
//! the identity and environment of a function parameter may not.
use super::*;

impl<'a, const TRACE: bool> Builder<'a, '_, TRACE> {
    fn fixed(&mut self, binding: Binding) -> Option<Term> {
        let name = Name(FIXED.checked_add(self.fixed)?);
        self.fixed += 1;
        self.plan.bindings.push(binding);
        Some(Term::Value(name))
    }

    pub(super) fn literal(&mut self, w: Word) -> Option<Term> {
        self.fixed(Binding::Literal(w))
    }

    pub(super) fn import(&mut self, src: Src) -> Option<Term> {
        self.plan.bindings.push(Binding::Root(src));
        self.capture(cache::root(self.vm, src)?, 0)
    }

    fn capture(&mut self, v: &'a V, depth: u8) -> Option<Term> {
        if depth > 12 {
            return None;
        }
        self.fuel = self.fuel.checked_sub(1)?;
        if matches!(v, V::Width(..)) {
            self.plan.bindings.push(Binding::Width);
            return Some(Term::Width);
        }
        // Rebind a small, immutable captured tuple alongside its closure.
        // Its components already have fixed names; unpacking them again
        // inside each callback would make a tree read depend on the capture.
        if let V::Tuple(fields, false) = v
            && fields.len() <= 16
            && fields
                .iter()
                .all(|x| matches!(Cell::input(x), Some(Cell::Scalar(_))))
        {
            self.fuel = self.fuel.checked_sub(fields.len())?;
            self.plan.bindings.push(Binding::Product(fields.len()));
            let slots = fields
                .iter()
                .map(|_| self.fixed(Binding::Scalar))
                .collect::<Option<Terms>>()?;
            let i = self.tuples.len();
            self.tuples.push(slots);
            return Some(Term::Tuple(i));
        }
        if Cell::input(v).is_some() {
            return self.fixed(Binding::Data);
        }
        let (id, up, prefix) = cache::function(v)?;
        self.plan
            .bindings
            .push(Binding::Function(id, up.len(), prefix.len()));
        let prefix = self.inputs(prefix, depth)?;
        let up = self.inputs(up, depth)?;
        Some(self.closure(id, up, prefix))
    }

    fn inputs(&mut self, xs: &'a [V], depth: u8) -> Option<Terms> {
        if xs.len() > 16 {
            return None;
        }
        xs.iter().map(|x| self.capture(x, depth + 1)).collect()
    }

    pub(super) fn closure(&mut self, id: u32, up: Terms, prefix: Terms) -> Term {
        if up.is_empty() && prefix.is_empty() {
            return Term::Code(id);
        }
        let i = self.functions.len();
        self.functions.push(Callable { id, up, prefix });
        Term::Function(i)
    }

    pub(super) fn strict(&self, target: Term) -> Option<u32> {
        let (id, captures): (_, &[Term]) = match target {
            Term::Code(id) => (id, &[]),
            Term::Function(i) => (self.functions[i].id, &self.functions[i].up),
            _ => return None,
        };
        let f = self.vm.p.functions.get(id as usize)?;
        // A selected numeric dictionary follows the lexical captures.
        // Only the guarded, representation-preserving Widen can use it.
        let suffix = captures.get(f.lexical..)?;
        (eligible(f) && suffix.iter().all(|x| matches!(x, Term::Width)) && f.arity <= 16)
            .then_some(id)
    }

    // A true return closes this path with a tail transfer. A forced
    // nullary argument is a non-tail call even though its own last
    // instruction can be a tail invocation of the recursive function.
    pub(super) fn call(
        &mut self,
        path: &mut Vec<Frame>,
        target: Term,
        mut args: Terms,
        dest: u32,
        mode: CallMode,
    ) -> Option<bool> {
        if !matches!(mode.edge, Edge::Ordinary | Edge::Invoke) {
            return None;
        }
        let id = self.strict(target)?;
        let p = self.vm.p;
        let f = &p.functions[id as usize];
        let mut callee = target;
        if let Term::Function(i) = target {
            let c = &self.functions[i];
            if !c.prefix.is_empty() {
                let mut all = c.prefix.clone();
                all.extend_from_slice(&args);
                args = all;
                callee = self.closure(id, c.up.clone(), Terms::new());
            }
        }
        if args.len() > f.arity {
            return None;
        }
        let outer = path.len() == 1;
        let frame = path.last_mut()?;
        if args.len() < f.arity {
            let up = match callee {
                Term::Function(i) => self.functions[i].up.clone(),
                _ => Terms::new(),
            };
            frame.put(dest, self.closure(id, up, args))?;
            return Some(false);
        }

        for (i, arg) in args.iter().enumerate() {
            match arg {
                Term::Code(_) | Term::Function(_) => self.plan.grants.push(f.grants + i),
                // Tagged permissions can differ for each component.
                Term::Tuple(t) => {
                    self.mobile_tuple |=
                        self.tuples[*t].iter().any(|x| !matches!(x, Term::Value(_)))
                }
                Term::Width => return None,
                Term::Value(_) => (),
            }
        }
        let (cost, root) = f.enter(p, id, Some(frame.root), mode);
        if id == self.id {
            if root != id || callee != path[0].regs[0] {
                return None;
            }
            let mut inputs = [Name(0); ARGS];
            for (i, (&actual, &param)) in args.iter().zip(&self.params).enumerate() {
                if let Term::Value(_) = param {
                    inputs[i] = actual.value()?;
                } else if actual != param {
                    return None;
                }
            }
            if !self.child(inputs[self.tree]) {
                return None;
            }
            let tail = outer && mode.tail;
            let result = if tail {
                None
            } else {
                Some(self.bind(path.last_mut()?, dest)?)
            };
            self.recursive = true;
            self.plan.code.push(Step::Descend {
                args: inputs,
                cost,
                result,
            });
            return Some(tail);
        }
        if cost != 0 || path.len() >= 12 {
            return None;
        }
        path.push(Frame::new(f.pc, root, callee, &args, dest));
        Some(false)
    }
}
