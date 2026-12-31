//! ScalarCheckDAG. The first expansion stays in the program for the
//! ordinary solver and instruction checks. Later applications with the
//! same fixed inputs only need the exact result type during checking.
use super::*;

// The i-th distinct private read in the result becomes coordinate i.
// Keep repeated occurrences tied, without retaining the original slots.
pub(super) struct Product {
    cells: Vec<Base>,
    tree: Projection,
}

impl Output {
    fn private(
        d: &Driver<'_>,
        value: &Data,
        annotation: Option<&Node>,
        start: Position,
        end: Position,
    ) -> Option<Self> {
        let private = |i| start.cell < i && i <= end.cell;
        if let Data::Scalar(base, Expr::Read(slot)) = value {
            return (private(*slot) && annotation.is_none_or(|ty| Shape::Read(*base).exact(d, ty)))
                .then_some(Self::Scalar(*base));
        }
        if !matches!(value, Data::Tuple(_)) {
            return None;
        }
        let mut leaves = Vec::new();
        let mut budget = MAX_SHAPE;
        let shape = Shape::input(d, value, &mut leaves, &mut budget)?;
        if leaves.is_empty() || annotation.is_some_and(|ty| !shape.exact(d, ty)) {
            return None;
        }
        let mut cells = Vec::new();
        let mut slots = Vec::with_capacity(leaves.len());
        let mut index = FxHashMap::default();
        for leaf in leaves {
            let Data::Scalar(base, Expr::Read(slot)) = leaf else {
                return None;
            };
            if !private(slot) {
                return None;
            }
            let id = *index.entry(slot).or_insert_with(|| {
                cells.push(base);
                cells.len() - 1
            });
            if cells[id] != base {
                return None;
            }
            slots.push(id);
        }
        Some(Self::Product(Box::new(Product {
            cells,
            tree: Projection { shape, slots },
        })))
    }

    pub(super) fn witness(&self, d: &mut Driver<'_>) -> Data {
        let mut fresh = |b| d.store(b, Expr::Literal(Driver::filler(b)));
        match self {
            Self::Scalar(base) => fresh(*base),
            Self::Product(product) => {
                let cells: Vec<_> = product.cells.iter().copied().map(fresh).collect();
                product.tree.read(&cells)
            }
            Self::Project(_) => unreachable!("a projection uses the current arguments"),
        }
    }
}

impl Input {
    pub(super) fn scalar(
        self,
        d: &Driver<'_>,
        f: &Rc<Definition>,
        children: &[Child],
        result: &Data,
        start: Position,
        end: Position,
        numeric: Option<Rc<rows::arithmetic::Selection>>,
    ) -> Option<Rc<Summary>> {
        if !self.shape.scalars() {
            return None;
        }
        let output = Output::private(d, result, f.result.as_ref(), start, end)?;

        let mut code = Private {
            args: &self.leaves,
            start,
            end,
            position: start,
            remaining: MAX_TRACE,
        };
        let mut frames = 1;
        for child in children {
            if !child.summary.input.scalars() {
                return None;
            }
            code.until(d, child.start)?;
            code.position = child.end;
            frames = frames.max(1 + child.summary.frames);
        }
        code.until(d, end)?;
        let mut syntax = Syntax {
            parameters: &self.parameters,
            locals: Vec::new(),
            children: children.iter(),
            remaining: MAX_TRACE,
        };
        syntax.expr(d, &f.body)?;
        if syntax.children.next().is_some() {
            return None;
        }
        Some(Rc::new(Summary {
            _owner: f.clone(),
            input: self.shape,
            numeric,
            output,
            frames,
        }))
    }
}

impl Shape {
    fn scalars(&self) -> bool {
        match self {
            Self::Read(_) | Self::Literal(_) => true,
            Self::Tuple(ts) => ts.iter().all(Self::scalars),
            Self::List(_) | Self::Empty => false,
        }
    }
}

// Only private, forward, scalar code may disappear. A read must refer
// to a bound scalar argument or an earlier cell in this invocation.
struct Private<'a> {
    args: &'a [Data],
    start: Position,
    end: Position,
    position: Position,
    remaining: usize,
}

impl Private<'_> {
    fn read(&self, slot: usize) -> bool {
        (self.start.cell < slot && slot <= self.position.cell)
            || self
                .args
                .iter()
                .any(|v| matches!(v, Data::Scalar(_, Expr::Read(i)) if *i == slot))
    }

    fn expr(&mut self, e: &Expr) -> Option<()> {
        self.remaining = self.remaining.checked_sub(1)?;
        match e {
            Expr::Literal(_) => Some(()),
            Expr::Read(i) if self.read(*i) => Some(()),
            Expr::Ascribe(mask, x) if mask.sole_atom().is_some() => self.expr(x),
            Expr::Binary(_, a, b) => {
                self.expr(a)?;
                self.expr(b)
            }
            Expr::Branch(c, a, b) => {
                self.expr(c)?;
                self.expr(a)?;
                self.expr(b)
            }
            _ => None,
        }
    }

    fn until(&mut self, d: &Driver<'_>, stop: Position) -> Option<()> {
        let begin = self.position;
        let mut cells = d.cells.tail(begin.cell)?.iter();
        for step in d.steps.get(begin.pc..stop.pc)? {
            self.remaining = self.remaining.checked_sub(1)?;
            let forward = self.position.pc + 1..=self.end.pc;
            match step {
                Step::Eval(i)
                    if *i == self.position.cell && matches!(d.publish[*i], Event::Private) =>
                {
                    self.expr(cells.next()?)?;
                    self.position.cell += 1;
                }
                Step::Unless { test, target }
                    if forward.contains(target) && self.read(*test + 1) =>
                {
                    ()
                }
                Step::Jump(target) if forward.contains(target) => (),
                _ => return None,
            }
            self.position.pc += 1;
        }
        (self.position == stop).then_some(())
    }
}

// Match only resolved primitive operators and ordinary positional
// applications. Every nested call must have its own certificate at the
// same site. In particular a cached lowering cannot hide its depth.
struct Syntax<'a> {
    parameters: &'a [Formal],
    locals: Vec<String>,
    children: std::slice::Iter<'a, Child>,
    remaining: usize,
}

impl Syntax<'_> {
    fn expr(&mut self, d: &Driver<'_>, n: &Node) -> Option<()> {
        self.remaining = self.remaining.checked_sub(1)?;
        match n.kind() {
            K::OperatorChain => match &*d.chains.get(n)? {
                expression::Chain::Group(g) => self.group(d, g),
                expression::Chain::Application { nodes, .. } => self.application(d, nodes),
            },
            K::IntegerLiteral | K::FloatLiteral => Some(()),
            K::IdentifierExpression => {
                let name = plain_identifier(n)?;
                (self.locals.iter().any(|s| s == name)
                    || self.parameters.iter().any(|p| p.name == name))
                .then_some(())
            }
            K::ParenthesizedExpression if product::comma(n) => {
                n.children().try_for_each(|child| self.expr(d, &child))
            }
            K::ParenthesizedExpression => self.expr(d, &single(n).ok()?),
            K::IndentedStatementBlock => self.block(d, n),
            K::BracedStatementBlockExpression if !product::record_literal(n) => self.block(d, n),
            K::IfExpression => {
                let (test, left, right) =
                    super::super::super::super::branch::condition::split_if(n).ok()?;
                self.expr(d, &test)?;
                self.expr(d, &left)?;
                self.expr(d, &right)
            }
            _ => None,
        }
    }

    // Only immutable, unannotated value bindings in the order actually
    // checked by Driver::sequence. Never skip a definition or a marker.
    fn block(&mut self, d: &Driver<'_>, n: &Node) -> Option<()> {
        let outer = self.locals.len();
        let mut statements = n
            .children()
            .filter(|s| s.kind() != K::BlockStatementSeparator)
            .peekable();
        while let Some(stmt) = statements.next() {
            self.remaining = self.remaining.checked_sub(1)?;
            match d.statements.get(&stmt)? {
                bindings::LocalStep::Value(_, pat, rhs) => {
                    let id = one(pat, K::IdentifierPattern).ok()?;
                    if !has_tokens(&id, [K::Identifier]) || single(&pat.parent()?).ok()? != *pat {
                        return None;
                    }
                    let name = identifier(&id).ok()?;
                    if matches!(name.as_str(), "_" | "true" | "false") {
                        return None;
                    }
                    self.expr(d, rhs)?;
                    self.locals.push(name);
                }
                bindings::LocalStep::Expr(last) if statements.peek().is_none() => {
                    self.expr(d, last)?;
                    self.locals.truncate(outer);
                    return Some(());
                }
                _ => return None,
            }
        }
        None
    }

    fn group(&mut self, d: &Driver<'_>, group: &SavedGroup) -> Option<()> {
        self.remaining = self.remaining.checked_sub(1)?;
        match group {
            Tree::Operand(nodes) => self.application(d, nodes),
            Tree::Binary(op, left, right) if op.method().is_some() => {
                self.group(d, left)?;
                self.group(d, right)
            }
            _ => None,
        }
    }

    fn application(&mut self, d: &Driver<'_>, nodes: &[Node]) -> Option<()> {
        let (head, args) = nodes.split_first()?;
        // Numeric selectors from a tuple have no method dispatch. The
        // producer was checked at this shape, including every argument.
        let mut args = args;
        while let [rest @ .., field] = args {
            if field.kind() != K::FieldTail {
                break;
            }
            self.remaining = self.remaining.checked_sub(1)?;
            product::index(field)?;
            args = rest;
        }
        let Some(last) = args.last() else {
            return self.expr(d, head);
        };
        plain_identifier(head)?;
        let mut arity = 0;
        for node in args {
            match node.kind() {
                K::MlArgument => {
                    self.expr(d, &single(node).ok()?)?;
                    arity += 1;
                }
                K::CallTail => {
                    let supplied = Arguments::read(node).ok()?;
                    if supplied.named_end != 0 || supplied.items.is_empty() {
                        return None;
                    }
                    arity += supplied.items.len();
                    for (_, arg) in supplied.items {
                        self.expr(d, &arg)?;
                    }
                }
                _ => return None,
            }
        }
        let child = self.children.next()?;
        let Shape::Tuple(params) = child.summary.input.as_ref() else {
            return None;
        };
        (child.site == *last && params.len() == arity).then_some(())
    }
}
