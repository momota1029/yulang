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
        let mut parts = chain.children().peekable();
        let Some(a) = parts.next() else {
            return Ok(None);
        };
        let left = parts.next_if(|n| n.kind() == K::IndexTail);
        let Some(op) = parts.next_if(|n| n.kind() == K::InfixOperatorUse) else {
            return Ok(None);
        };
        let b = parts.next().ok_or_else(|| unsupported(chain))?;
        let right = parts.next_if(|n| n.kind() == K::IndexTail);
        if parts.next().is_some() {
            return Err(unsupported(chain));
        }
        let op = match self.lib.binary_operator(&op)? {
            Infix::Add => Op::Add,
            Infix::Sub => Op::Sub,
            Infix::Eq => Op::Eq,
            Infix::Other => return Err(unsupported(chain)),
        };
        Ok(Some(Expr::Binary(
            op,
            Box::new(self.operand(&a, left)?),
            Box::new(self.operand(&b, right)?),
        )))
    }

    fn operand(&mut self, atom: &Node, tail: Option<Node>) -> Result<Expr<A>, Diagnostic> {
        let Some(index) = tail else {
            return self.atom(atom);
        };
        if atom.kind() == K::IdentifierExpression {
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
        if first.kind() == K::IdentifierExpression && parts.next().is_none() {
            let name = self.resolve(&first)?;
            if tail.kind() == K::IndexTail {
                return self.indexed(name, &tail);
            }
            let arg = argument(&tail)?;
            match name {
                Name::Function(i) => return Ok(Expr::Call(i, Box::new(self.expr(&arg)?))),
                Name::Consumer(f) => return self.dispatch(f, &arg),
                _ => {}
            }
        }
        Err(unsupported(chain))
    }

    fn atom(&mut self, n: &Node) -> Result<Expr<A>, Diagnostic> {
        match n.kind() {
            K::ParenthesizedExpression
                if tokens(n).map(|t| t.kind()).eq([K::LParen, K::RParen]) =>
            {
                self.expr(&one(n, K::OperatorChain)?)
            }
            K::IntegerLiteral => Ok(Expr::Literal(Value::Num(number(n)?))),
            K::IdentifierExpression => match identifier(n)?.as_str() {
                "true" => Ok(Expr::Literal(Value::Bit(true))),
                "false" => Ok(Expr::Literal(Value::Bit(false))),
                _ => match self.resolve(n)? {
                    Name::Param => Ok(Expr::Read(0)),
                    Name::Slot(i, _) => Ok(Expr::Read(i)),
                    Name::Capture(pos) => Ok(Expr::Capture(pos)),
                    Name::Literal(v) => Ok(Expr::Literal(v)),
                    _ => Err(unsupported(n)),
                },
            },
            K::StringLiteral => self.string(n),
            K::IfExpression => {
                let [yes, no] = children(n, [K::IfArm, K::ElseArm])?;
                let [c, a] = children(&yes, [K::Condition, K::OperatorChain])?;
                self.branch(&c, &a, &one(&no, K::OperatorChain)?)
            }
            K::CaseExpression => self.case(n),
            _ => Err(unsupported(n)),
        }
    }

    fn branch(&mut self, test: &Node, yes: &Node, no: &Node) -> Result<Expr<A>, Diagnostic> {
        Ok(Expr::Branch(
            Box::new(self.expr(&one(test, K::OperatorChain)?)?),
            Box::new(self.expr(yes)?),
            Box::new(self.expr(no)?),
        ))
    }

    fn case(&mut self, n: &Node) -> Result<Expr<A>, Diagnostic> {
        let [test, block] = children(n, [K::CaseScrutinee, K::CaseBlock])?;
        if let Some(e) = self.inline_case(&test, &block)? {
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
        self.branch(&test, &yes, &no)
    }

    fn string(&mut self, node: &Node) -> Result<Expr<A>, Diagnostic> {
        let parts = message::parts(node, Ok).map_err(|n| unsupported(&n))?;
        let mut chunks = Vec::with_capacity(parts.len());
        for part in parts {
            chunks.push(match part {
                Part::Text(t) => Expr::Literal(Value::Text(t)),
                Part::Value(e) => Expr::Display(Box::new(self.expr(&e)?)),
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
