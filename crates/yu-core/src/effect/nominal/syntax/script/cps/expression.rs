use super::super::super::operators::Infix;
use super::*;
use condition::{Group, Tree};

impl Builder<'_> {
    pub(super) fn expr(&mut self, chain: &Node, depth: usize) -> Check<usize> {
        // Bound the experimental recursive descent, including flat operator
        // chains, independently of the existing front end's limits.
        if depth >= 96 || chain.kind() != K::OperatorChain {
            return Err(unsupported(chain));
        }
        let ns = chain.children().collect::<Vec<_>>();
        if ns.len() > 96 {
            return Err(unsupported(chain));
        }
        let tree = condition::parse(self.lib, &ns, chain)?;
        self.group(&tree, chain, depth + 1)
    }

    fn group(&mut self, group: &Group<'_>, site: &Node, depth: usize) -> Check<usize> {
        if depth >= 96 {
            return Err(unsupported(site));
        }
        match group {
            Tree::Operand(ns) => self.operand(ns, site, depth),
            Tree::Binary(op, left, right) => {
                let prim = match op {
                    Infix::Add => Primitive::Add,
                    Infix::Sub => Primitive::Sub,
                    Infix::Mul => Primitive::Mul,
                    Infix::Less => Primitive::Less,
                    Infix::Greater => Primitive::Greater,
                    Infix::Eq => Primitive::Eq,
                    _ => return Err(unsupported(site)),
                };
                let lhs = self.group(left, site, depth + 1)?;
                let rhs = self.group(right, site, depth + 1)?;
                let operands = self.emit(Op::Pair(lhs, rhs));
                self.binaries.push((operands, prim));
                Ok(operands)
            }
            _ => Err(unsupported(site)),
        }
    }

    fn operand(&mut self, ns: &[Node], site: &Node, depth: usize) -> Check<usize> {
        let (head, tails) = ns.split_first().ok_or_else(|| unsupported(site))?;
        let (mut f, args) = match tails {
            [path, arg, rest @ ..]
                if path.kind() == K::PathTail && head.kind() == K::IdentifierExpression =>
            {
                let key = self.operation(head, path)?;
                let x = self.argument(arg, depth + 1)?;
                (self.emit(Op::Request(key, x)), rest)
            }
            _ => (self.atom(head, depth + 1)?, tails),
        };
        for tail in args {
            // The strict call frame holds the callee outside the lexical
            // environment. The argument uses the same slots as the callee.
            let x = self.argument(tail, depth + 1)?;
            f = self.emit(Op::App(f, x));
        }
        Ok(f)
    }

    pub(super) fn argument(&mut self, n: &Node, depth: usize) -> Check<usize> {
        if n.kind() == K::CallTail && acts::empty_call(n).is_ok() {
            return Ok(self.emit(Op::Lit(Word::Unit)));
        }
        self.expr(&expressions::argument(n)?, depth)
    }

    fn atom(&mut self, n: &Node, depth: usize) -> Check<usize> {
        match n.kind() {
            K::IdentifierExpression => {
                let name = plain_identifier(n).ok_or_else(|| unsupported(n))?;
                if let Some(&at) = self.names.get(name).and_then(|levels| levels.last()) {
                    return Ok(self.emit(Op::Var(self.depth - at - 1)));
                }
                match name {
                    "true" | "false" => {
                        Ok(self.emit(Op::Lit(Word::Scalar(Value::Bit(name == "true")))))
                    }
                    _ => Err(unsupported(n)),
                }
            }
            K::IntegerLiteral => {
                Ok(self.emit(Op::Lit(Word::Scalar(Value::Num(expressions::number(n)?)))))
            }
            K::ParenthesizedExpression if acts::empty_call(n).is_ok() => {
                Ok(self.emit(Op::Lit(Word::Unit)))
            }
            K::ParenthesizedExpression
                if tokens(n).map(|t| t.kind()).eq([K::LParen, K::RParen]) =>
            {
                self.expr(&one(n, K::OperatorChain)?, depth)
            }
            K::LambdaExpression => {
                let words = tokens(n).collect::<Vec<_>>();
                if !words
                    .iter()
                    .map(|t| t.kind())
                    .eq([K::Backslash, K::Identifier, K::Arrow])
                {
                    return Err(unsupported(n));
                }
                let name = words[1].text();
                self.push(name);
                let body = self.expr(&one(n, K::OperatorChain)?, depth)?;
                self.pop(name);
                Ok(self.emit(Op::Lam(body)))
            }
            K::CatchExpression => self.handler(n, depth),
            K::IfExpression => {
                let (test, y, no) = condition::split_if(n)?;
                let test = self.expr(&test, depth)?;
                let y = self.expr(&y, depth)?;
                let no = self.expr(&no, depth)?;
                Ok(self.emit(Op::Branch(test, y, no)))
            }
            _ => Err(unsupported(n)),
        }
    }
}
