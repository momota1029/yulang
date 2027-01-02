//! Operators and control flow. Each branch writes the same register at
//! its join, so the unselected branch cannot evaluate an argument.
use super::super::super::Selection;
use super::*;
use crate::effect::nominal::syntax::script::labels;
use crate::effect::nominal::syntax::script::record_literal;
use condition::{Group, Tree};

pub(super) fn arithmetic(op: Infix) -> Option<Arithmetic> {
    Some(match op {
        Infix::Add => Arithmetic::Add,
        Infix::Sub => Arithmetic::Sub,
        Infix::Mul => Arithmetic::Mul,
        Infix::Div => Arithmetic::Div,
        Infix::Less => Arithmetic::Less,
        Infix::Greater => Arithmetic::Greater,
        Infix::Eq => Arithmetic::Eq,
        _ => return None,
    })
}

pub(super) fn application_length(tails: &[Node]) -> usize {
    tails
        .iter()
        .take_while(|t| {
            matches!(
                t.kind(),
                K::MlArgument | K::ColonApplicationTail | K::CallTail
            )
        })
        .count()
}

impl Compiler<'_> {
    pub(super) fn expr(&mut self, n: &Node, d: usize) -> Check<Src> {
        let dst = self.top;
        let x = self.unconverted(n, d)?;
        let x = self.convert(n, dst, x)?;
        let tag = self.facts.representations.get(n).cloned().flatten();
        Ok(self.cast(x, tag))
    }

    fn unconverted(&mut self, n: &Node, d: usize) -> Check<Src> {
        if d >= 96 {
            return Err(unsupported(n));
        }
        match n.kind() {
            K::OperatorChain => {
                let fresh;
                let ns = if let Some(saved) = self.facts.operands(n) {
                    saved
                } else {
                    fresh = n.children().collect::<smallvec::SmallVec<[Node; 3]>>();
                    &fresh
                };
                if ns.len() > 192 {
                    return Err(unsupported(n));
                }
                if let [parts @ .., scope] = ns
                    && scope.kind() == K::WithBodyTail
                {
                    let old = self.bound.len();
                    let dst = self.top;
                    self.with_scope(scope, d)?;
                    let x = self.chain(n, parts, d + 1)?;
                    self.close(old);
                    Ok(self.place(dst, x))
                } else {
                    self.chain(n, ns, d)
                }
            }
            K::IndentedStatementBlock => self.block(n, d),
            K::ForStatement => self.for_loop(n, d),
            K::PostfixIfExpression => self.conditional(n, d),
            K::BracedStatementBlockExpression if !record_literal(n) => self.block(n, d),
            K::BracedStatementBlockExpression => self.record(n, d),
            _ => Err(unsupported(n)),
        }
    }

    fn chain(&mut self, n: &Node, ns: &[Node], d: usize) -> Check<Src> {
        let link = self.namespace.map(|(link, _)| link);
        if let Some((op, end)) =
            crate::effect::nominal::syntax::script::expression::index_prefix(ns)
        {
            let dst = self.top;
            let rhs = condition::parse_in(self.lib, link, end, n)?;
            let value = self.group(&rhs, n, d + 1)?;
            return Ok(self.produce(
                dst,
                Instr::Range(dst, Src::Small(0), value, op == Infix::Inclusive),
            ));
        }
        if !self.retries.is_empty()
            && let Some(name) = labels::retry(n, ns)
            && let Some((_, _, pc)) = self
                .retries
                .iter()
                .rev()
                .find(|(key, level, _)| key == &name && *level == self.scopes.len())
        {
            self.emit(Instr::Jump(*pc));
            return Ok(Src::Unit);
        }
        if let Some((operand, ty)) =
            crate::effect::nominal::syntax::script::expression::ascription(ns)?
        {
            let tree = condition::parse_in(self.lib, link, operand, n)?;
            let x = self.group(&tree, n, d + 1)?;
            let shape = self.argument_shape(&ty, 0)?;
            return Ok(self.cast(x, shape));
        }
        if let Some((op, rest)) = ns.split_first()
            && op.kind() == K::PrefixOperatorUse
            && tokens(op).next().is_some_and(|t| t.text() == "return")
        {
            let dst = self.top;
            let key = self.control_key(Control::Return);
            let (label, rest) = if let [id, arg, ..] = rest
                && arg.kind() == K::MlArgument
                && let Some(name) = labels::name(id)
            {
                (Some(self.read(&name, id)?), &rest[1..])
            } else {
                (None, rest)
            };
            let tree = condition::parse_in(self.lib, link, rest, n)?;
            let x = self.group(&tree, n, d + 1)?;
            return Ok(self.produce(
                dst,
                match label {
                    Some(to) => Instr::Addressed(dst, key, to, x),
                    None => Instr::Send(dst, key, x),
                },
            ));
        }
        if let Some((suffix, head)) = ns
            .split_last()
            .filter(|(n, _)| n.kind() == K::SuffixOperatorUse)
        {
            let dst = self.top;
            let tree = condition::parse_in(self.lib, link, head, n)?;
            let start = self.group(&tree, n, d + 1)?;
            let exclude = match tokens(suffix)
                .next()
                .map(|t| t.text().to_owned())
                .as_deref()
            {
                Some("<..") => true,
                Some("..") => false,
                _ => return Err(unsupported(suffix)),
            };
            return Ok(self.produce(dst, Instr::OpenRange(dst, start, exclude)));
        }
        let tree = condition::parse_in(self.lib, link, ns, n)?;
        self.group(&tree, n, d + 1)
    }

    fn group(&mut self, tree: &Group<'_>, site: &Node, d: usize) -> Check<Src> {
        if d >= 96 {
            return Err(unsupported(site));
        }
        let dst = self.top;
        match tree {
            Tree::Operand(nodes) => self.operand(nodes, site, d + 1),
            Tree::Not(t) => {
                let x = self.predicate(d, |c| c.group(t, site, d + 1))?;
                Ok(self.produce(dst, Instr::Not(dst, x)))
            }
            Tree::Negate(_, t) => {
                let x = self.group(t, site, d + 1)?;
                // Negative literals can be direct operands too. Leave
                // floats (including signed zero) and wider results on
                // the usual multiplication path.
                if let Src::Small(n) = x
                    && let Some(negative) = n.checked_neg()
                {
                    self.top = dst;
                    return Ok(Src::Small(negative));
                }
                Ok(self.produce(dst, Instr::Binary(dst, Arithmetic::Mul, Src::Small(-1), x)))
            }
            Tree::Prelude(op, left, Some(right)) => {
                let (body, false) = self.lib.bodies.body(op).ok_or_else(|| unsupported(op))? else {
                    return Err(unsupported(op));
                };
                // The Prelude loader checked two ordinary binders. Keep
                // both values alive across the lazy test inside the body.
                let body = self.facts.infix_bodies.get(*op).unwrap_or(&body);
                let f = self.expr(body, d + 1)?;
                let x = self.group(left, site, d + 1)?;
                let bound = self.call(dst, f, &[x]);
                let y = self.group(right, site, d + 1)?;
                Ok(self.call(dst, bound, &[y]))
            }
            Tree::Declared {
                op,
                lazy,
                left,
                right,
            } => {
                let scope = self.namespace.ok_or_else(|| unsupported(op))?;
                let f = match self.module_value(scope, op, &[])? {
                    Some((f, _)) => f,
                    None => {
                        let token = tokens(op).next().ok_or_else(|| unsupported(op))?;
                        self.read(token.text(), op)?
                    }
                };
                // Only batch a known complete stage. An earlier pattern or
                // a computation parameter needs the checked script path.
                let Src::Function(id) = f else {
                    return Err(unsupported(op));
                };
                let fun = &self.p.functions[id as usize];
                if fun.arity != 2 || fun.delayed != 0 {
                    return Err(unsupported(op));
                }
                let x = self.declared_operand(left, *lazy, site, d + 1)?;
                let y = self.declared_operand(right, *lazy, site, d + 1)?;
                let result = self.call(dst, f, &[x, y]);
                self.mark_edge(if *lazy { op } else { site });
                Ok(result)
            }
            Tree::Binary(Infix::ShortCircuit { stop, close_right }, a, b) => {
                let x = self.predicate(d, |c| c.group(a, site, d + 1))?;
                let test = self.place(dst, x);
                let gate = self.emit(Instr::Unless(test, 0));
                let skip = if *stop {
                    let skip = self.emit(Instr::Jump(0));
                    self.patch(gate);
                    skip
                } else {
                    gate
                };
                self.top = dst;
                let y = if *close_right {
                    self.predicate(d, |c| c.group(b, site, d + 1))?
                } else {
                    self.group(b, site, d + 1)?
                };
                self.place(dst, y);
                self.patch(skip);
                Ok(Src::Local(dst))
            }
            Tree::Projection(op, arg) => {
                let op: &Node = std::borrow::Borrow::borrow(op);
                let token = tokens(op).next().ok_or_else(|| unsupported(op))?;
                if self.names.contains_key(token.text()) {
                    let f = self.read(token.text(), op)?;
                    let x = self.group(arg, site, d + 1)?;
                    Ok(self.call(dst, f, &[x]))
                } else if self
                    .lib
                    .projections
                    .get(token.text())
                    .is_some_and(|name| name == "throw")
                {
                    let x = self.group(arg, site, d + 1)?;
                    Ok(self.produce(dst, Instr::Throw(dst, x)))
                } else {
                    Err(unsupported(op))
                }
            }
            Tree::Binary(Infix::Pipe, arg, callee) => {
                let f = self.group(callee, site, d + 1)?;
                if let Src::Function(id) = f
                    && self.p.functions[id as usize].delayed != 0
                {
                    return Err(unsupported(site));
                }
                let x = self.group(arg, site, d + 1)?;
                Ok(self.call(dst, f, &[x]))
            }
            Tree::Binary(op @ (Infix::Inclusive | Infix::HalfOpen), a, b) => {
                let x = self.group(a, site, d + 1)?;
                let y = self.group(b, site, d + 1)?;
                Ok(self.produce(dst, Instr::Range(dst, x, y, *op == Infix::Inclusive)))
            }
            Tree::Binary(op, a, b) => {
                let op = arithmetic(*op).ok_or_else(|| unsupported(site))?;
                let x = self.group(a, site, d + 1)?;
                let y = self.group(b, site, d + 1)?;
                self.emit_binary(dst, op, (x, y), site, b.start())
            }
            _ => Err(unsupported(site)),
        }
    }

    fn declared_operand(
        &mut self,
        operand: &Group<'_>,
        lazy: bool,
        site: &Node,
        d: usize,
    ) -> Check<Src> {
        if !lazy {
            return self.group(operand, site, d);
        }
        // The user's thunk is an ordinary function accepting unit.
        let params = [bindings::Param::name("_")];
        let id = self.reserve(&params);
        self.p.functions[id as usize].depth = Depth::Open(Default::default());
        self.function_code(id, &params, None, None, d, |c| {
            c.group(operand, site, d + 1)
        })
    }

    pub(super) fn emit_binary(
        &mut self,
        dst: u32,
        op: Arithmetic,
        (x, y): (Src, Src),
        site: &Node,
        pos: u32,
    ) -> Check<Src> {
        if let Some(id) = self.operator(site, pos)? {
            self.dependency(id);
            return Ok(self.call(dst, Src::Function(id), &[x, y]));
        }
        let x = self.operand_width(x, site, pos, op)?;
        // Only after resolving the operator and its numeric dictionary.
        // Keep a wider result and every non-integer operation on the tape.
        if self.debug.is_none()
            && self.top == dst
            && let (Src::Small(a), Src::Small(b)) = (x, y)
            && let Some(n) = match op {
                Arithmetic::Add => a.checked_add(b),
                Arithmetic::Sub => a.checked_sub(b),
                Arithmetic::Mul => a.checked_mul(b),
                _ => None,
            }
        {
            return Ok(Src::Small(n));
        }
        Ok(self.produce(dst, Instr::Binary(dst, op, x, y)))
    }

    // RegisterCalls.linked_read. Module keys denote checked declaration
    // positions. Local binders retain their spelling and take precedence
    // for bare reads. A qualified path uses the declaration's own scope.
    fn module_value(
        &mut self,
        (link, position): (&Link, Option<usize>),
        head: &Node,
        tails: &[Node],
    ) -> Check<Option<(Src, usize)>> {
        // A nullfix use carries an operator token even when the checker
        // resolved it to a value. Look up that binding before loop control.
        let operator;
        let name = match head.kind() {
            K::IdentifierExpression => {
                let Some(name) = plain_identifier(head) else {
                    return Ok(None);
                };
                name
            }
            K::NullfixOperatorUse => {
                operator = identifier(head)?;
                operator.as_str()
            }
            K::InfixOperatorUse => {
                operator = tokens(head)
                    .next()
                    .ok_or_else(|| unsupported(head))?
                    .text()
                    .to_owned();
                operator.as_str()
            }
            _ => return Ok(None),
        };
        let n = tails.iter().take_while(|t| t.kind() == K::PathTail).count();
        let path;
        let key = if n == 0 {
            if (head.kind() != K::InfixOperatorUse && matches!(name, "true" | "false"))
                || self.names.contains_key(name)
            {
                return Ok(None);
            }
            let prebound = || position.is_none() && self.declarations.contains(name);
            let Some(key) = link.value_key(position, name, head, prebound)? else {
                return Ok(None);
            };
            key
        } else if name != "builtin"
            && let Some(scope) = link.path_scope(position, head)
            && scope.has_module(name)
        {
            path = scope.path(head, &tails[..n])?;
            &path
        } else {
            return Ok(None);
        };
        let value = if self.names.contains_key(key) {
            self.read(key, head)?
        } else {
            self.reserve_read(link, key, head)?
        };
        Ok(Some((value, n)))
    }

    fn operand(&mut self, nodes: &[Node], site: &Node, d: usize) -> Check<Src> {
        let dst = self.top;
        if d >= 96 {
            return Err(unsupported(site));
        }
        // An effect method encloses its entire receiver. Direct fields,
        // companion methods and roles are selected at a different stage.
        if let Some(i) = nodes.iter().rposition(|part| {
            part.kind() == K::FieldTail
                && matches!(self.facts.selections.get(part), Some(Selection::Effect(_)))
        }) {
            let tail = &nodes[i];
            let Some(Selection::Effect(owner)) = self.facts.selections.get(tail) else {
                unreachable!()
            };
            let key = format!("{owner}::{}", identifier(tail)?);
            let f = self
                .library_function(&key, tail)?
                .ok_or_else(|| unsupported(tail))?;
            let body = self.defer(d, |c| c.operand(&nodes[..i], site, d + 1))?;
            let result = self.call(dst, f, &[body]);
            return self.tails(dst, result, &nodes[i + 1..], d);
        }
        let (head, mut tails) = nodes.split_first().ok_or_else(|| unsupported(site))?;
        // A labelled prefix return leaves an ML argument at the
        // head of its value expression. Preserve its following tails.
        if head.kind() == K::MlArgument {
            let x = self.expr(&one(head, K::OperatorChain)?, d + 1)?;
            return self.tails(dst, x, tails, d);
        }
        if let Some(namespace) = self.namespace
            && let Some((value, consumed)) = self.module_value(namespace, head, tails)?
        {
            return self.named_tails(dst, value, &tails[consumed..], d);
        }
        if let [field, args @ ..] = tails {
            let label = if field.kind() == K::FieldTail
                && identifier(field).ok().as_deref() == Some("again")
            {
                labels::name(head)
            } else if plain_identifier(head) == Some("again")
                && !self.names.contains_key("again")
                && field.kind() == K::MlArgument
            {
                let id = one(&one(field, K::OperatorChain)?, K::IdentifierExpression)?;
                labels::name(&id)
            } else {
                None
            };
            if let Some(name) = label {
                let f = self.read(&name, head)?;
                return self.apply(dst, f, args, d);
            }
        }
        if head.kind() == K::NullfixOperatorUse {
            let name = identifier(head)?;
            if matches!(name.as_str(), "last" | "next" | "redo") && !self.names.contains_key(&name)
            {
                return self.control_call(&name, tails, head, d);
            }
        }
        let f = if head.kind() == K::NullfixOperatorUse {
            self.read(&identifier(head)?, head)?
        } else if head.kind() == K::SymbolExpression {
            let unary = tails.first().is_some_and(|n| {
                matches!(
                    n.kind(),
                    K::CallTail | K::MlArgument | K::ColonApplicationTail
                )
            });
            self.constructor(&format!(":{}", identifier(head)?), unary)
        } else if head.kind() == K::IdentifierExpression {
            let spelling = if let Some(label) = labels::name(head) {
                label
            } else {
                bindings::binding_name(head)?
            };
            let name = spelling.as_str();
            if !self.facts.reference_args.is_empty()
                && let Some((arg, remaining)) = tails
                    [tails.iter().take_while(|t| t.kind() == K::PathTail).count()..]
                    .split_first()
                && self.facts.reference_args.contains(arg)
            {
                let args = arguments(arg)?;
                let [record] = args.as_slice() else {
                    return Err(unsupported(arg));
                };
                let x = if let Some(fields) =
                    crate::effect::nominal::syntax::script::product::argument_record(record)
                {
                    self.record(&fields, d + 1)?
                } else {
                    self.expr(record, d + 1)?
                };
                return self.tails(dst, x, remaining, d);
            }
            if let Some(key) = name.strip_prefix('$') {
                let r = self.read(&format!("&{key}"), head)?;
                self.reference_read(dst, r, head)?
            } else if name.starts_with('&')
                && tails.last().is_some_and(|t| t.kind() == K::AssignmentTail)
            {
                return self.update(name, head, tails, d);
            } else if let Some((path, rest)) =
                tails.split_first().filter(|(p, _)| p.kind() == K::PathTail)
            {
                let count = rest.iter().take_while(|n| n.kind() == K::PathTail).count();
                let (owner, leaf) = crate::effect::nominal::syntax::script::linked::member(
                    name.into(),
                    path.clone(),
                    rest[..count].iter().cloned(),
                )?;
                let path = &leaf;
                let name = self.variant_owner(&owner);
                tails = &rest[count..];
                let path_name = identifier(path)?;
                if let Some(x) = self.error_member(name, &path_name, head, &mut tails, d)? {
                    x
                } else if name == "sub" && path_name == "sub" && !self.operations.contains_key(name)
                {
                    return self.control_call(name, tails, head, d);
                } else if let Some(f) =
                    self.library_function(&format!("{name}::{path_name}"), path)?
                {
                    f
                } else if let Some(unary) = self.variant(Some(name), &path_name) {
                    self.constructor(&format!("{name}::{path_name}"), unary)
                } else if let Some(request) = self.request(name, &path_name, head)? {
                    request
                } else if plain_identifier(head) == Some(name) {
                    Src::Operation(self.operation(head, path)? as u32)
                } else {
                    return Err(unsupported(path));
                }
            } else if matches!(name, "true" | "false") {
                // A bare literal takes precedence over a binding with the
                // same spelling. A qualified path has already been resolved.
                Src::Bit(name == "true")
            } else if !self.names.contains_key(name)
                && let Some((key, unary)) = self.bare_variant(head, name)?
            {
                self.constructor(&key, unary)
            } else if !self.names.contains_key(name)
                && matches!(name, "return" | "last" | "next" | "redo" | "sub")
            {
                return self.control_call(name, tails, head, d);
            } else if matches!(name, "say" | "print" | "println") && !self.names.contains_key(name)
            {
                let [arg] = tails else {
                    return Err(unsupported(head));
                };
                let args = arguments(arg)?;
                let [x] = args.as_slice() else {
                    return Err(unsupported(arg));
                };
                let x = self.expr(x, d)?;
                let x = self.display_value(arg, dst, x)?;
                self.emit(Instr::Write(x, name != "print"));
                self.top = dst;
                return Ok(Src::Unit);
            } else if !self.names.contains_key(name)
                && let Some(f) = self.library_function(name, head)?
            {
                f
            } else {
                let (f, entry) = self.named(name, head)?;
                if entry.is_some() {
                    let count = application_length(tails);
                    if count > 0 {
                        let value = self.apply_entry(dst, f, entry, None, &tails[..count], d)?;
                        return self.tails(dst, value, &tails[count..], d);
                    }
                }
                f
            }
        } else {
            self.atom(head, d)?
        };

        self.named_tails(dst, f, tails, d)
    }

    fn named_tails(&mut self, dst: u32, f: Src, tails: &[Node], d: usize) -> Check<Src> {
        // A bare empty named structure is already an instance. Keep
        // the constructor if an explicit record still needs evaluation.
        let f = if let Src::Function(id) = f
            && let Some(layout) = self.members.empty.get(&id)
            && application_length(tails) == 0
        {
            self.build(dst, Product::Struct(*layout, Args::default()))
        } else {
            f
        };
        self.tails(dst, f, tails, d)
    }

    pub(super) fn tails(
        &mut self,
        dst: u32,
        mut f: Src,
        mut tails: &[Node],
        d: usize,
    ) -> Check<Src> {
        while let Some((tail, rest)) = tails.split_first() {
            if tail.kind() == K::IndexTail {
                let method = self.selected(dst, f, tail, &[], d)?;
                let i = self.expr(&one(&one(tail, K::IndexItem)?, K::OperatorChain)?, d)?;
                f = if let Some((call, _)) = method {
                    self.call(dst, call, &[i])
                } else {
                    self.produce(dst, Instr::Index(dst, f, i))
                };
                tails = rest;
            } else if tail.kind() == K::FieldTail {
                if matches!(self.facts.selections.get(tail), Some(Selection::Label)) {
                    return self.label_call(dst, f, &identifier(tail)?, rest, tail, d);
                }
                let (value, n) = self.select_member(dst, f, tail, rest, d)?;
                f = value;
                tails = &rest[n..];
            } else if crate::effect::nominal::syntax::script::product::structural_projection(tail) {
                f = self.project_all(dst, f, tail, d)?;
                tails = rest;
            } else {
                let count = application_length(tails);
                if count == 0 {
                    return Err(unsupported(tail));
                }
                f = self.apply(dst, f, &tails[..count], d)?;
                tails = &tails[count..];
            }
        }
        Ok(f)
    }

    pub(super) fn scalar(&mut self, n: &Node) -> Check<Option<Src>> {
        Ok(Some(match n.kind() {
            K::IntegerLiteral => self.constant(Value::Num(expressions::number(n)?)),
            K::FloatLiteral => self.constant(Value::float(list::float(n)?)),
            K::ParenthesizedExpression if acts::empty_call(n).is_ok() => Src::Unit,
            K::StringLiteral if n.first_child().is_none() => {
                let mut s = String::new();
                for part in format::parts(n).map_err(|node| unsupported(&node))? {
                    let message::Part::Text(t) = part else {
                        return Ok(None);
                    };
                    s.push_str(&t);
                }
                self.constant(Value::Text(s.into()))
            }
            _ => return Ok(None),
        }))
    }

    fn atom(&mut self, n: &Node, d: usize) -> Check<Src> {
        if let Some(x) = self.scalar(n)? {
            return Ok(x);
        }
        match n.kind() {
            K::ParenthesizedExpression
                if tokens(n).map(|t| t.kind()).eq([K::LParen, K::RParen]) =>
            {
                self.expr(&one(n, K::OperatorChain)?, d)
            }
            K::StringLiteral => self.interpolation(n, d),
            K::InlineMathExpression | K::BlockMathExpression => self.formula(n, d),
            K::LambdaExpression => self.lambda(n, d),
            K::ListExpression => self.list(n, d),
            K::ParenthesizedExpression => self.tuple(n, d),
            K::CaseExpression => self.case(n, d),
            K::BracedStatementBlockExpression => self.expr(n, d),
            K::IfExpression => self.conditional(n, d),
            K::CatchExpression => self.handler(n, d),
            _ => Err(unsupported(n)),
        }
    }

    pub(super) fn interpolation(&mut self, n: &Node, d: usize) -> Check<Src> {
        let dst = self.top;
        let mut parts = smallvec::SmallVec::<[Src; 4]>::new();
        for chunk in format::parts(n).map_err(|bad| unsupported(&bad))? {
            let x = match chunk {
                message::Part::Text(s) => self.constant(Value::Text(s)),
                message::Part::Value((expr, spec)) => {
                    let at = self.top;
                    let value = self.expr(&expr, d)?;
                    let value = self.display_value(&expr, at, value)?;
                    let fmt = spec.map(|f| {
                        self.p.formats.push(f);
                        self.p.formats.len() as u32 - 1
                    });
                    self.produce(at, Instr::Format(at, value, fmt))
                }
            };
            parts.push(x);
        }
        Ok(self.join_text(dst, &parts))
    }

    // RegisterCalls.gather_text. Evaluate each hole in its own slot.
    // Only the final concatenation is delayed across a suspension.
    fn join_text(&mut self, dst: u32, parts: &[Src]) -> Src {
        match parts {
            [] => self.constant(Value::Text("".into())),
            [one] => *one,
            _ => {
                let args = self.args(parts);
                self.build(dst, Product::Text(args))
            }
        }
    }

    fn formula(&mut self, n: &Node, d: usize) -> Check<Src> {
        use crate::effect::nominal::syntax::yumark::math::{Part, plan};
        let dst = self.top;
        let layout = self.layout(n, "math")?;
        if layout.positional || layout.keys.len() != 1 || layout.keys[0].as_ref() != "mathml" {
            return Err(unsupported(n));
        }
        self.fields.insert("mathml".into());
        let fresh;
        let parts = if let Some(parts) = self.facts.formulas.get(n) {
            parts.as_ref()
        } else {
            // No concrete visit was needed for an uncalled definition.
            fresh = plan(n)?;
            fresh.as_slice()
        };
        let mut operands = smallvec::SmallVec::<[Src; 4]>::new();
        for part in parts {
            operands.push(match part {
                Part::Text(text) => self.constant(Value::Text(text.as_str().into())),
                Part::Embed(expr) => {
                    let slot = self.top;
                    let value = self.expr(expr, d + 1)?;
                    self.project(slot, value, Projection::Named(layout.keys[0].clone()))
                }
            });
        }
        let text = self.join_text(dst, &operands);
        let args = self.args(&[text]);
        let layout = self.product_layout(layout);
        Ok(self.build(dst, Product::Struct(layout, args)))
    }

    fn conditional(&mut self, n: &Node, d: usize) -> Check<Src> {
        let dst = self.top;
        let (arms, fallback) =
            crate::effect::nominal::syntax::script::control::branches(n, |test, body| {
                Ok((test, body))
            })?;
        let mut joins = Vec::new();
        for (test, body) in arms {
            self.top = dst;
            let cond = self.predicate(d, |c| c.expr(&test, d + 1))?;
            let gate = self.emit(Instr::Unless(cond, 0));
            self.top = dst;
            let yes = self.expr(&body, d + 1)?;
            if fallback.is_some() {
                self.place(dst, yes);
            } else {
                let wrap = self.constructor("opt::just", true);
                self.call(dst, wrap, &[yes]);
            }
            joins.push(self.emit(Instr::Jump(0)));
            self.patch(gate);
        }
        self.top = dst;
        let no = match fallback {
            Some(body) => self.expr(&body, d + 1)?,
            None => self.constructor("opt::nil", false),
        };
        self.place(dst, no);
        for join in joins {
            self.patch(join);
        }
        Ok(Src::Local(dst))
    }
}

pub(super) fn arguments(tail: &Node) -> Check<Vec<Node>> {
    if !matches!(
        tail.kind(),
        K::CallTail | K::MlArgument | K::ColonApplicationTail
    ) {
        return Err(unsupported(tail));
    }
    let args = tail.children().collect::<Vec<_>>();
    if args.is_empty()
        || args.iter().any(|arg| {
            !matches!(
                arg.kind(),
                K::OperatorChain | K::IndentedStatementBlock | K::BracedStatementBlockExpression
            )
        })
    {
        return Err(unsupported(tail));
    }
    Ok(args)
}
