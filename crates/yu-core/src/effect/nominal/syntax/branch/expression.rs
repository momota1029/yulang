use super::super::{
    children,
    expressions::{argument, number, strip},
    identifier,
    message::{self, Part},
    operators::Infix,
    tokens,
};
use super::{Annotation, Diagnostic, Expr, K, Name, Node, Scope, Value, convert, one, unsupported};
use crate::recursive::branch::Op;

impl<A> Scope<'_, A> {
    pub(super) fn expr(&mut self, node: &Node) -> Result<Expr<A>, Diagnostic> {
        let chain = strip(node)?;
        if let Some(tail) = chain
            .last_child()
            .filter(|n| n.kind() == K::TypeAnnotationTail)
        {
            let Annotation::Scalar(ty) = Annotation::read(self.types, &tail)? else {
                return Err(unsupported(&tail));
            };
            let mut parts = chain.children().peekable();
            let atom = parts.next().ok_or_else(|| unsupported(&chain))?;
            let index = parts.next_if(|n| n.kind() == K::IndexTail);
            // Parentheses give a compound expression its own chain.
            // Never drop an unprocessed operator or call before "as".
            if parts.next().as_ref() != Some(&tail) {
                return Err(unsupported(&chain));
            }
            return Ok(Expr::Ascribe(ty, Box::new(self.operand(&atom, index)?)));
        }
        if let Some(v) = self.lib.literal(&chain)? {
            return Ok(Expr::Literal(convert(v)));
        }
        if let Some(binary) = self.binary(&chain)? {
            return Ok(binary);
        }
        if self.at.is_some()
            && chain
                .children()
                .nth(1)
                .is_some_and(|n| n.kind() == K::PathTail)
            && let Some(x) = self.qualified(&chain.children().collect::<Vec<_>>())?
        {
            return Ok(x);
        }
        if let Some((key, arg)) = self.constructor(&chain)? {
            return Ok(Expr::Make(
                self.layout(key.owner),
                key.tag,
                arg.map(|n| self.expr(&n).map(Box::new)).transpose()?,
            ));
        }
        self.application(&chain)
    }

    fn binary(&mut self, chain: &Node) -> Result<Option<Expr<A>>, Diagnostic> {
        // Keep the common single infix case free of temporary syntax trees.
        let mut parts = chain.children();
        let Some(first) = parts.next() else {
            return Ok(None);
        };
        if first.kind() != K::PrefixOperatorUse {
            let Some(op) = parts.next() else {
                return Ok(None);
            };
            if op.kind() == K::InfixOperatorUse {
                if let (Some(last), None) = (parts.next(), parts.next()) {
                    let kind = self.lib.binary_operator(&op)?;
                    let a = Box::new(self.atom(&first)?);
                    let b = Box::new(self.atom(&last)?);
                    return Self::combine(kind, a, b, &op).map(Some);
                }
            } else if !parts.any(|n| n.kind() == K::InfixOperatorUse) {
                return Ok(None);
            }
        }
        let nodes: Vec<_> = chain.children().collect();
        let g = super::condition::parse(self.lib, &nodes, chain)?;
        self.condition(g, chain).map(Some)
    }

    fn condition(
        &mut self,
        g: super::condition::Group<'_>,
        site: &Node,
    ) -> Result<Expr<A>, Diagnostic> {
        use super::condition::Group;
        let bit = |v| Box::new(Expr::Literal(Value::Bit(v)));
        Ok(match g {
            Group::Operand([head, field, arg]) => self.again(head, field, arg)?,
            Group::Operand([atom]) => self.atom(atom)?,
            Group::Operand([a, b]) if b.kind() == K::IndexTail => {
                self.operand(a, Some(b.clone()))?
            }
            Group::Operand([a, b])
                if super::super::value_name(a)
                    && matches!(b.kind(), K::CallTail | K::MlArgument) =>
            {
                self.apply(a, b)?
            }
            Group::Operand([op, n])
                if op.kind() == K::PrefixOperatorUse
                    && matches!(n.kind(), K::IntegerLiteral | K::FloatLiteral)
                    && tokens(op)
                        .next()
                        .is_some_and(|t| self.lib.is_negation(t.text())) =>
            {
                Expr::Literal(if n.kind() == K::FloatLiteral {
                    Value::float(-super::super::list::float(n)?)
                } else {
                    Value::Num(-number(n)?)
                })
            }
            Group::Operand(nodes) => self.qualified(nodes)?.ok_or_else(|| unsupported(site))?,
            Group::Projection(op, arg) => {
                // A local function can shadow an imported projection.
                // Leave the actual method call to the script elaborator.
                let word = tokens(op).next().ok_or_else(|| unsupported(op))?;
                match self.resolve_name(word.text().to_owned(), op) {
                    Ok(Name::Function(i)) => Expr::Call(i, Box::new(self.condition(*arg, site)?)),
                    Err(e) if !matches!(e.cause, super::super::Cause::Unknown(_)) => return Err(e),
                    _ => return Err(unsupported(op)),
                }
            }
            Group::Not(arg) => {
                Expr::Branch(Box::new(self.condition(*arg, site)?), bit(false), bit(true))
            }
            Group::Binary(op, a, b) => {
                let left = Box::new(self.condition(*a, site)?);
                let right = Box::new(self.condition(*b, site)?);
                return Self::combine(op, left, right, site);
            }
        })
    }

    fn combine(
        op: Infix,
        left: Box<Expr<A>>,
        right: Box<Expr<A>>,
        site: &Node,
    ) -> Result<Expr<A>, Diagnostic> {
        let bit = |v| Box::new(Expr::Literal(Value::Bit(v)));
        Ok(match op {
            Infix::ShortCircuit { stop, close_right } => {
                let next = if close_right {
                    Box::new(Expr::Branch(right, bit(true), bit(false)))
                } else {
                    right
                };
                let (yes, no) = if stop {
                    (bit(true), next)
                } else {
                    (next, bit(false))
                };
                Expr::Branch(left, yes, no)
            }
            Infix::Add => Expr::Binary(Op::Add, left, right),
            Infix::Sub => Expr::Binary(Op::Sub, left, right),
            Infix::Mul => Expr::Binary(Op::Mul, left, right),
            Infix::Div => Expr::Binary(Op::Div, left, right),
            Infix::Eq => Expr::Binary(Op::Eq, left, right),
            Infix::Less => Expr::Binary(Op::Less, left, right),
            Infix::Greater => Expr::Binary(Op::Greater, left, right),
            Infix::Inclusive | Infix::HalfOpen | Infix::Pipe | Infix::Other => {
                return Err(unsupported(site));
            }
        })
    }

    fn operand(&mut self, atom: &Node, tail: Option<Node>) -> Result<Expr<A>, Diagnostic> {
        let Some(index) = tail else {
            return self.atom(atom);
        };
        if super::super::value_name(atom) {
            let name = self.resolve(atom)?;
            return self.indexed(name, &index);
        }
        Err(unsupported(atom))
    }

    fn indexed(&mut self, name: Name, tail: &Node) -> Result<Expr<A>, Diagnostic> {
        match name {
            Name::List(span) => self.read_index(span, tail),
            Name::Capture(pos) if tail.kind() == K::IndexTail => {
                let key = one(&one(tail, K::IndexItem)?, K::OperatorChain)?;
                Ok(Expr::CapturedIndex(pos, Box::new(self.expr(&key)?)))
            }
            _ => Err(unsupported(tail)),
        }
    }

    fn application(&mut self, chain: &Node) -> Result<Expr<A>, Diagnostic> {
        let mut parts = chain.children();
        let first = parts.next().ok_or_else(|| unsupported(chain))?;
        let Some(tail) = parts.next() else {
            if first.kind() == K::BracedStatementBlockExpression {
                return (self.read_action)(self, chain);
            }
            return self.atom(&first);
        };
        if (tail.kind() == K::MlArgument
            || (tail.kind() == K::FieldTail && super::super::label_name(&first).is_some()))
            && let Some(arg) = parts.next()
        {
            if parts.next().is_some() {
                return Err(unsupported(chain));
            }
            return self.again(&first, &tail, &arg);
        }
        if tail.kind() == K::FieldTail
            || (tail.kind() == K::PathTail
                && first.kind() == K::IdentifierExpression
                && identifier(&first)? != "builtin")
        {
            return (self.read_action)(self, chain);
        }
        if tail.kind() == K::PathTail {
            let msg = message::abort_arg(chain).map_err(|n| unsupported(&n))?;
            return Ok(Expr::Abort(Box::new(self.expr(&msg)?)));
        }
        if super::super::value_name(&first) && parts.next().is_none() {
            return self.apply(&first, &tail);
        }
        Err(unsupported(chain))
    }

    fn qualified(&mut self, nodes: &[Node]) -> Result<Option<Expr<A>>, Diagnostic> {
        let (Some(at), [head, tail @ ..]) = (self.at, nodes) else {
            return Ok(None);
        };
        if head.kind() != K::IdentifierExpression || identifier(head)? == "builtin" {
            return Ok(None);
        }
        let n = tail.iter().take_while(|x| x.kind() == K::PathTail).count();
        if n == 0 {
            return Ok(None);
        }
        let key = at.path(head, &tail[..n])?;
        let site = &tail[n - 1];
        let name = self.lookup(&key, &identifier(site)?, site)?;
        Ok(Some(match &tail[n..] {
            [] => Self::read_name(name, site)?,
            [arg] => self.applied(name, site, arg)?,
            _ => return Err(unsupported(site)),
        }))
    }

    fn read_name(name: Name, n: &Node) -> Result<Expr<A>, Diagnostic> {
        match name {
            Name::Param => Ok(Expr::Read(0)),
            Name::Slot(i, _) => Ok(Expr::Read(i)),
            Name::Capture(pos) => Ok(Expr::Capture(pos)),
            Name::Literal(v) => Ok(Expr::Literal(v)),
            _ => Err(unsupported(n)),
        }
    }

    fn apply(&mut self, first: &Node, tail: &Node) -> Result<Expr<A>, Diagnostic> {
        let name = self.resolve(first)?;
        self.applied(name, first, tail)
    }

    fn applied(&mut self, name: Name, first: &Node, tail: &Node) -> Result<Expr<A>, Diagnostic> {
        if tail.kind() == K::IndexTail {
            return self.indexed(name, tail);
        }
        let arg = argument(tail)?;
        match name {
            Name::Function(i) => Ok(Expr::Call(i, Box::new(self.expr(&arg)?))),
            Name::Consumer(f) => self.dispatch(f, &arg),
            _ => Err(unsupported(first)),
        }
    }

    fn atom(&mut self, n: &Node) -> Result<Expr<A>, Diagnostic> {
        match n.kind() {
            K::ParenthesizedExpression
                if tokens(n).map(|t| t.kind()).eq([K::LParen, K::RParen]) =>
            {
                self.expr(&one(n, K::OperatorChain)?)
            }
            K::FloatLiteral => Ok(Expr::Literal(Value::float(super::super::list::float(n)?))),
            K::IntegerLiteral => Ok(Expr::Literal(Value::Num(number(n)?))),
            K::IdentifierExpression | K::NullfixOperatorUse => match identifier(n)?.as_str() {
                "true" => Ok(Expr::Literal(Value::Bit(true))),
                "false" => Ok(Expr::Literal(Value::Bit(false))),
                _ => Self::read_name(self.resolve(n)?, n),
            },
            K::StringLiteral => self.string(n),
            K::IfExpression => {
                let (c, a, b) = super::condition::split_if(n)?;
                self.branch_expr(&c, &a, &b)
            }
            K::CaseExpression => self.case(n),
            _ => Err(unsupported(n)),
        }
    }

    fn branch_expr(&mut self, test: &Node, yes: &Node, no: &Node) -> Result<Expr<A>, Diagnostic> {
        Ok(Expr::Branch(
            Box::new(self.expr(test)?),
            Box::new(self.expr(yes)?),
            Box::new(self.expr(no)?),
        ))
    }

    fn case(&mut self, n: &Node) -> Result<Expr<A>, Diagnostic> {
        let case = super::decision::Case::read(n)?;
        if case.ordered(self.types)? {
            let input = self.expr(&case.subject)?;
            let address = self.lift_case(&case)?;
            return Ok(Expr::Call(address, Box::new(input)));
        }
        let block = case.block;
        if let Some(e) = self.inline_case(&case.subject, &block)? {
            return Ok(e);
        }
        let mut arms = [None, None];
        for arm in block.children().filter(|n| n.kind() != K::CaseArmSeparator) {
            if arm.kind() != K::CaseArm {
                return Err(unsupported(&arm));
            }
            let [pat, b] = children(&arm, [K::Pattern, K::OperatorChain])?;
            let head = one(&pat, K::IdentifierPattern)?;
            let index = match identifier(&head)?.as_str() {
                "false" => 0,
                "true" => 1,
                _ => return Err(unsupported(&pat)),
            };
            if arms[index].replace(b).is_some() {
                return Err(unsupported(&arm));
            }
        }
        let [Some(no), Some(yes)] = arms else {
            return Err(unsupported(&block));
        };
        self.branch_expr(&case.subject, &yes, &no)
    }

    fn string(&mut self, node: &Node) -> Result<Expr<A>, Diagnostic> {
        let parts = message::with_escapes(node, super::super::format::field, |_| None)
            .map_err(|n| unsupported(&n))?;
        let mut chunks = Vec::with_capacity(parts.len());
        for part in parts {
            chunks.push(match part {
                Part::Text(t) => Expr::Literal(Value::Text(t)),
                Part::Value((e, None)) => Expr::Display(Box::new(self.expr(&e)?)),
                Part::Value((e, Some(fmt))) => {
                    Expr::Format(Box::new(fmt), Box::new(self.expr(&e)?))
                }
            });
        }
        let parts_len = chunks.len();
        Ok(concat(&mut chunks.into_iter(), parts_len))
    }
}

// Preserve left-to-right evaluation and avoid deep left-associated appends.
fn concat<A>(parts: &mut impl Iterator<Item = Expr<A>>, n: usize) -> Expr<A> {
    match n {
        0 => Expr::Literal(Value::Text("".into())),
        1 => parts.next().unwrap(),
        _ => Expr::Binary(
            Op::Append,
            Box::new(concat(parts, n / 2)),
            Box::new(concat(parts, n - n / 2)),
        ),
    }
}
