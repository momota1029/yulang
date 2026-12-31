//! Close a callback over its lexical arguments, not the caller's register
//! numbers. A virtual partial application has no run-time identity: it can
//! only be consumed by another checked application in this same traversal.
use super::*;
use cache::Part;

pub(super) struct Callee {
    pub(super) id: u32,
    pub(super) captures: Vec<Term>,
    pub(super) supplied: Vec<Term>,
}

impl<const T: bool> Builder<'_, '_, T> {
    pub(super) fn input(&mut self, src: Src) -> Option<Term> {
        let src = if let Src::Take(i) = src {
            Src::Local(i)
        } else {
            src
        };
        if let Some(&(_, term)) = self.inputs.iter().find(|&&(s, _)| s == src) {
            return Some(term);
        }
        let term = match src {
            Src::Small(_) | Src::Const(_) | Src::Bit(_) => {
                Term::Value(self.literal(self.m.number_operand(src)?)?)
            }
            Src::Function(id) => self.function(id, vec![], vec![])?,
            Src::Local(_) | Src::Up(_) | Src::Global(_) => {
                self.external(Location::new(src), &self.m.read(src).ok()?)?
            }
            _ => return None,
        };
        self.inputs.push((src, term));
        Some(term)
    }

    fn external(&mut self, at: Location, v: &V) -> Option<Term> {
        if at.captures.len() > 8 || self.body.bindings.len() >= 64 {
            return None;
        }
        if let Some((kind, bits)) = Word::number(v).and_then(Kind::pack) {
            self.body.bindings.push((at, Guard::Word(kind)));
            let i = self.args.inputs.len();
            self.args.inputs.push(bits);
            return Some(Term::Value(self.emit(kind, Op::Input(i))?));
        }
        // Only a symbolic handle survives lowering. A send through
        // this handle additionally checks its live crossings at entry,
        // including on a cache hit (Template::permits).
        match v.numeric_view()? {
            V::Partial(p) if p.args.len() <= 16 => {
                self.body
                    .bindings
                    .push((at.clone(), Guard::Partial(p.args.len())));
                let mut target = at.clone();
                target.captures.push(Part::Target);
                let Term::Function(i) = self.external(target, &p.callee)? else {
                    return None;
                };
                let mut supplied = Vec::new();
                for (j, x) in p.args.iter().enumerate() {
                    let mut arg = at.clone();
                    arg.captures.push(Part::Argument(j));
                    supplied.push(self.external(arg, x)?);
                }
                let f = &mut self.functions[i];
                f.supplied.extend(supplied);
                (f.supplied.len() < self.p.functions[f.id as usize].arity)
                    .then_some(Term::Function(i))
            }
            V::Function(id) => {
                self.body.bindings.push((at, Guard::Function(*id, 0)));
                self.function(*id, vec![], vec![])
            }
            V::Closure(id, c) if c.guard.is_none() && c.captures.len() <= 16 => {
                self.body
                    .bindings
                    .push((at.clone(), Guard::Function(*id, c.captures.len())));
                let mut terms = Vec::new();
                for (i, x) in c.captures.iter().enumerate() {
                    let mut field = at.clone();
                    field.captures.push(Part::Capture(i));
                    terms.push(self.external(field, x)?);
                }
                self.function(*id, terms, vec![])
            }
            V::Struct(_, false) | V::Record(_, false) | V::Tuple(_, false) => {
                let i = self.body.bindings.len();
                self.body.bindings.push((at, Guard::Object));
                Some(Term::Object(i))
            }
            _ if !v.mobile() => {
                let (column, guard) = if let Some(c) = Column::pairs(v) {
                    (c, Guard::Pairs)
                } else if let Some(c) = Column::products(v) {
                    let guard = Guard::Products(c.layout()?.clone());
                    (c, guard)
                } else {
                    let Some(c) = Column::new(v) else {
                        // A flat list of tuples need not have packed storage.
                        return self.short_list(at, v);
                    };
                    let guard = Guard::Column(c.kind());
                    (c, guard)
                };
                let binding = self.body.bindings.len();
                self.body.bindings.push((at, guard));
                let i = self.args.columns.len();
                self.args.columns.push(column);
                Some(Term::Column(i, binding))
            }
            _ => None,
        }
    }

    pub(super) fn project(&mut self, x: Term, key: u32) -> Option<Term> {
        let projection = self.p.projections.get(key as usize)?;
        match (x, projection) {
            (Term::Tuple(i) | Term::List(i), Projection::Item(j)) => {
                return self.products[i].get(*j).copied();
            }
            (Term::Prefix(i, len), Projection::Item(j)) => {
                return self.prefix_item(i, len, *j);
            }
            (Term::Prefix(..) | Term::List(_), Projection::Length) => {
                return Some(Term::Value(self.list_length(x)?));
            }
            (Term::Record(i, keys), Projection::Named(name)) => {
                let j = self.names[keys].iter().position(|k| k == name)?;
                return self.products[i].get(j).copied();
            }
            _ => (),
        }
        let Term::Object(i) = x else { return None };
        if !matches!(
            projection,
            Projection::Named(_) | Projection::Item(_) | Projection::Length
        ) {
            return None;
        }
        let mut at = self.body.bindings[i].0.clone();
        at.captures.push(Part::Project(key));
        let value = at.read(self.m)?;
        self.external(at, &value)
    }

    pub(super) fn element(&mut self, column: Option<Src>, i: Id) -> Option<Term> {
        match column {
            None => Some(Term::Value(i)),
            Some(src) => {
                let col = self.input(src)?;
                self.index(col, i)
            }
        }
    }

    // The original indexing operation must still run if any selected
    // row is too short, even when the indexed result is discarded.
    fn prefix_item(&mut self, list: usize, len: Id, index: usize) -> Option<Term> {
        let item = *self.products[list].get(index)?;
        let position = self.literal(Word::Int(index as i64))?;
        let valid = self.binary(Arithmetic::Less, position, len)?;
        self.emit(Kind::Bit, Op::Require(valid))?;
        Some(item)
    }

    pub(super) fn index(&mut self, col: Term, i: Id) -> Option<Term> {
        if self.kind(i) != Kind::Int {
            return None;
        }
        if let Term::Array(c, version) = col {
            // Keep the checked write and use its source, not the write
            // node (which produces no value). See Dense.saved.
            if let Some(value) = self
                .available
                .forwarded(&self.body.plan.nodes, c, version, i)
            {
                return Some(Term::Value(value));
            }
            let c = self.current_array(c, version)?;
            return Some(Term::Value(self.emit(Kind::Int, Op::Peek(c, i))?));
        }
        if let Term::List(list) | Term::Prefix(list, _) = col {
            let Op::Constant(n) = self.body.plan.nodes[i].op else {
                return None;
            };
            let j = usize::try_from(n).ok()?;
            if let Term::Prefix(_, len) = col {
                return self.prefix_item(list, len, j);
            }
            return self.products[list].get(j).copied();
        }
        let Term::Column(j, _) = col else { return None };
        if let Some(layout) = self.args.columns[j].layout().cloned() {
            let width = self.literal(Word::Int(layout.width as i64))?;
            let first = self.binary(Arithmetic::Mul, i, width)?;
            return self.read_row(&layout.root, j, first, &mut 0);
        }
        if self.args.columns[j].is_pairs() {
            // Checked offsets preserve the ordinary index error even for
            // negative or overflowing indices. Both reads are in the
            // selected arm; only the resulting terms can be reused.
            let two = self.literal(Word::Int(2))?;
            let one = self.literal(Word::Int(1))?;
            let lo = self.binary(Arithmetic::Mul, i, two)?;
            let hi = self.binary(Arithmetic::Add, lo, one)?;
            let a = self.value(Kind::Int, Op::Read(j, lo))?;
            let b = self.value(Kind::Int, Op::Read(j, hi))?;
            return Some(self.tuple(vec![Term::Value(a), Term::Value(b)]));
        }
        let id = self.value(self.args.columns[j].kind(), Op::Read(j, i))?;
        Some(Term::Value(id))
    }

    pub(super) fn function(
        &mut self,
        id: u32,
        captures: Vec<Term>,
        supplied: Vec<Term>,
    ) -> Option<Term> {
        let i = self.functions.len();
        if i >= 64 {
            return None;
        }
        self.functions.push(Callee {
            id,
            captures,
            supplied,
        });
        Some(Term::Function(i))
    }

    pub(super) fn strict(&self, term: Term) -> Option<usize> {
        let Term::Function(i) = term else { return None };
        let f = self.p.functions.get(self.functions[i].id as usize)?;
        (f.delayed == 0 && f.erased == 0 && matches!(f.entry, Entry::Code)).then_some(i)
    }

    pub(super) fn apply(
        &mut self,
        parent: &mut Continuation,
        callee: Term,
        mut args: Vec<Term>,
        mode: CallMode,
        d: usize,
    ) -> Option<Term> {
        let i = self.strict(callee)?;
        let fun = &self.functions[i];
        let f = &self.p.functions[fun.id as usize];
        if !matches!(
            mode.edge,
            Edge::Ordinary | Edge::Conditional | Edge::Invoke | Edge::Dispatch
        ) || self.stack.len() >= 8
            || self.stack.iter().any(|&j| self.functions[j].id == fun.id)
            || f.arity > 16
        {
            return None;
        }
        if !fun.supplied.is_empty() {
            args.splice(..0, fun.supplied.iter().copied());
        }
        if args.len() < f.arity {
            return self.function(fun.id, fun.captures.clone(), args);
        }
        if args.len() != f.arity {
            return None;
        }
        for (j, &arg) in args.iter().enumerate() {
            match arg {
                Term::Function(_)
                    if matches!(self.p.permissions.get(f.grants + j), Some(Permission::Glob)) =>
                {
                    ()
                }
                Term::Tuple(_) | Term::List(_) | Term::Prefix(..) | Term::Record(..)
                    if self.plain(arg, &mut 32) =>
                {
                    ()
                }
                Term::Value(_) | Term::Column(..) | Term::Object(_) | Term::Unit => (),
                _ => return None,
            }
        }
        // Every non-scalar call charges at most one level. Guard the
        // longest inlined path on *each* activation, including cache hits.
        self.stack.push(i);
        self.body.depth = self.body.depth.max(self.stack.len());
        let saved = std::mem::replace(&mut self.item, 0);
        // Arguments are no longer needed separately. Reuse their allocation
        // for the inlined frame, with the callee in slot zero.
        args.insert(0, callee);
        let mut k = Continuation {
            slots: args,
            versions: std::mem::take(&mut parent.versions),
            installs: parent.installs,
        };
        let result = if let Some(inner) = inner::Tail::recognize(self.p, fun.id, mode) {
            self.inner_call(&mut k, inner)?
        } else {
            self.return_value(&mut k, f.pc, d + 1)?
        };
        parent.versions = k.versions;
        self.item = saved;
        self.stack.pop();
        Some(result)
    }
}
