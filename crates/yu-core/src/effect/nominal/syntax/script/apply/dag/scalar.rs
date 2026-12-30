//! ScalarCheckDAG. The first expansion stays in the program for the
//! ordinary solver and instruction checks. Later applications with the
//! same fixed inputs only need the exact result type during checking.
use super::*;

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
        let Data::Scalar(base, Expr::Read(slot)) = result else {
            return None;
        };
        if !(start.cell < *slot && *slot <= end.cell)
            || !self.shape.scalars()
            || f.result
                .as_ref()
                .is_some_and(|ty| !Shape::Read(*base).exact(d, ty))
        {
            return None;
        }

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
            output: Output::Scalar(*base),
            frames,
        }))
    }
}

impl Shape {
    fn scalars(&self) -> bool {
        matches!(self, Self::Tuple(ts) if ts.iter().all(|t| matches!(t, Self::Read(_) | Self::Literal(_))))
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
                self.parameters.iter().any(|p| p.name == name).then_some(())
            }
            K::ParenthesizedExpression if !product::comma(n) => self.expr(d, &single(n).ok()?),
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
        (child.site == *last && child.summary.input.width() == arity).then_some(())
    }
}
