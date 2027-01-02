use super::super::{
    branch::condition::{self, Group, Tree},
    expressions::number,
    list,
    message::Part,
    operators::Infix,
};
use super::*;
use crate::recursive::branch::primitive::Op as Primitive;
use product::Rendering;

// §3.2. Only the index owner admits these leading markers. Keep the
// endpoint in its original chain so ordinary binding powers still apply.
pub(super) fn index_prefix(nodes: &[Node]) -> Option<(Infix, &[Node])> {
    let (op, rest) = nodes.split_first()?;
    if op.kind() != K::PrefixOperatorUse {
        return None;
    }
    let range = match tokens(op).next()?.text() {
        ".." => Infix::Inclusive,
        "..<" => Infix::HalfOpen,
        _ => return None,
    };
    (op.parent()?.parent()?.kind() == K::IndexItem).then_some((range, rest))
}

// Immutable syntax for one driver. Release the table borrow before
// following a child, which can register a chain of its own.
#[derive(Default)]
pub(super) struct Chains(std::cell::RefCell<rustc_hash::FxHashMap<Node, Rc<Chain>>>);

impl Chains {
    pub(super) fn get(&self, n: &Node) -> Option<Rc<Chain>> {
        self.0.borrow().get(n).cloned()
    }

    fn insert(&mut self, n: &Node, chain: Rc<Chain>) {
        self.0.get_mut().insert(n.clone(), chain);
    }

    // This is the complete operand of an operator-free chain. A with
    // scope or any other prefix removed by the caller must not be saved.
    pub(super) fn operand(&self, n: &Node, ns: &[Node]) {
        self.0.borrow_mut().entry(n.clone()).or_insert_with(|| {
            #[cfg(test)]
            demand::SAVED.update(|n| n + 1);
            Rc::new(Chain::Application {
                nodes: apply::Operands::new(ns.iter().cloned().collect()),
                primitive: Default::default(),
            })
        });
    }

    pub(super) fn finish(&mut self) -> rustc_hash::FxHashMap<Node, Rc<Chain>> {
        std::mem::take(self.0.get_mut())
    }
}

pub(super) enum Chain {
    Group(condition::SavedGroup),
    Application {
        nodes: apply::Operands,
        primitive: std::cell::OnceCell<Box<PrimitivePlan>>,
    },
}

pub(super) struct PrimitivePlan {
    position: Option<usize>,
    op: Primitive,
    names: Option<Box<[NameArgument]>>,
}

impl PrimitivePlan {
    pub(super) fn at(&self, position: Option<usize>) -> Option<Primitive> {
        (self.position == position).then_some(self.op)
    }
}

// Reuse only the operand syntax that the ordinary application already
// resolved. Both representation sites and callback protection still run.
pub(super) struct NameArgument {
    chain: Node,
    name: Node,
}

impl NameArgument {
    fn read(d: &Driver<'_>, arg: &Node) -> Option<Self> {
        let chain = single(arg).ok()?;
        let Chain::Application { nodes, .. } = &*d.chains.get(&chain)? else {
            return None;
        };
        let [name] = &**nodes else { return None };
        (name.kind() == K::IdentifierExpression).then(|| Self {
            chain,
            name: name.clone(),
        })
    }

    pub(super) fn evaluate(&self, d: &mut Driver<'_>, env: &mut Env) -> Check<Data> {
        let mut value = d.apply(
            env,
            apply::View::Plain(std::slice::from_ref(&self.name)),
            &self.chain,
        )?;
        d.apply_representation(env, &self.chain, &mut value);
        Ok(value.protected(env))
    }
}

// The head may be a module or a constructor. Keep the spelling borrowed
// until a path, a constructed value or a diagnostic needs its own copy.
fn application_name(node: &Node) -> Check<Option<std::borrow::Cow<'_, str>>> {
    if let Some(name) = plain_identifier(node) {
        return Ok(Some(std::borrow::Cow::Borrowed(name)));
    }
    if spellings(&node.green())
        .next()
        .is_some_and(|(kind, _)| matches!(kind, K::Identifier | K::YmInlineCode))
    {
        return identifier(node).map(|s| Some(std::borrow::Cow::Owned(s)));
    }
    Ok(None)
}

// §4.2. The last tail annotates the entire operator chain. Keep its
// operand intact for both constraint generation and value conversion.
pub(super) fn ascription(nodes: &[Node]) -> Check<Option<(&[Node], Node)>> {
    if let [operand @ .., tail] = nodes
        && tail.kind() == K::TypeAnnotationTail
    {
        return Ok(Some((operand, one(tail, K::TypeExpression)?)));
    }
    Ok(None)
}

impl Driver<'_> {
    // OperandDemand.exact. Constraint collection needs the ordered
    // operands now. Only CPS also reads the table of all source sites.
    pub(super) fn retain_operands(&self) -> bool {
        #[cfg(test)]
        if demand::EAGER.get() {
            return true;
        }
        self.cps.is_some()
    }

    // §3c.4: the single bare name supplies unit to the verified
    // standard exit. This is not a name lookup rule for application heads.
    pub(super) fn bare_return(
        &self,
        position: Option<usize>,
        site: &Node,
        shadowed: impl FnOnce(&str) -> bool,
    ) -> Option<crate::effect::Mark> {
        const NAME: &str = "return";
        if site.kind() != K::IdentifierExpression
            || usize::from(site.text_range().len()) < NAME.len()
            || plain_identifier(site) != Some(NAME)
            || shadowed(NAME)
        {
            return None;
        }
        let mark = self.lib.escapes.operations.get(NAME).filter(|&prefix| {
            self.lib.standard_entry && self.lib.exit_operation("sub", NAME) == Some(prefix)
        })?;
        // Both a binding and a failed lookup must go through ordinary name
        // resolution, which distinguishes an uninitialized value from a
        // genuinely unbound name and schedules the former again.
        if !matches!(self.global_at(position, NAME, site), Ok(None))
            || self.shapes.contains_key(NAME)
            || self
                .link
                .is_some_and(|link| !matches!(link.local_structure(position, NAME, site), Ok(None)))
            || !matches!(self.types_at(site).resolve(site, None), Ok(None))
            || !matches!(self.types.resolve(site, None), Ok(None))
        {
            return None;
        }
        Some(mark.clone())
    }

    pub(super) fn expr(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        self.emit_expression(env, n)
            .and_then(|value| self.finish_expression(env, n, value))
    }

    // Complete expr(OperatorChain [IfExpression]) after the nested
    // conditional has been lowered by control::product_join.
    pub(super) fn finish_nested_if(
        &mut self,
        env: &mut Env,
        site: &Node,
        chain: &Node,
        value: Data,
    ) -> Check<Data> {
        let value = self.finish_expression(env, site, value)?;
        let value = self.constructor_payload(env, value, &mut &[][..], chain)?;
        self.finish_expression(env, chain, value)
    }

    fn finish_expression(&mut self, env: &Env, n: &Node, mut value: Data) -> Check<Data> {
        if let Some(to) = self.decisions.construction_casts.get(n).cloned() {
            value = self.construct_element(value, &to, n)?;
        }
        self.plan_empty(&mut value, n);
        if let Some(capture) = &mut self.cps {
            capture.expression(n, &value);
        }
        self.apply_representation(env, n, &mut value);
        Ok(value)
    }

    // Calls and pattern bindings already own a private scope. Let an
    // outer block consume it directly. Keep the original representation
    // table for the result, just as expr does when it copies the scope.
    pub(super) fn scoped_expr(&mut self, mut local: Env, n: &Node) -> Check<Data> {
        if n.kind() == K::IndentedStatementBlock
            || (n.kind() == K::BracedStatementBlockExpression && !product::record_literal(n))
        {
            let representations = local.representations.clone();
            let mut value = self.block(local, n)?;
            self.apply_scoped_representation(representations.as_deref(), n, &mut value);
            return Ok(value);
        }
        self.expr(&mut local, n)
    }

    fn emit_expression(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        // Grouping and ML argument wrappers have no runtime work of their own.
        // Strip them before entering the recursive compiler. Otherwise a nested
        // callback keeps an entire expression frame per wrapper on the stack.
        let mut inner;
        let mut n = n;
        loop {
            inner = match n.kind() {
                K::MlArgument => match single(n) {
                    Ok(child) => child,
                    Err(error) => return Err(error),
                },
                K::ParenthesizedExpression if !product::comma(n) => {
                    let mut children = n.children();
                    let Some(child) = children.next() else { break };
                    if children.next().is_some() {
                        break;
                    }
                    child
                }
                _ => break,
            };
            n = &inner;
        }
        match n.kind() {
            K::InlineMathExpression | K::BlockMathExpression => self.formula(env, n),
            K::InlineDocumentExpression | K::BlockDocumentExpression => {
                self.render_document(env, n)
            }
            K::OperatorChain => {
                // The operator table is fixed within one driver. The only
                // resolved heads kept here are direct builtin operations.
                if let Some(chain) = self.chains.get(n) {
                    return match &*chain {
                        Chain::Group(_) if self.depth == 0 => self.uncached_chain(env, n),
                        Chain::Group(group) => self.group(env, group, n),
                        // The complete child list also serves top-level expressions.
                        // Only nested calls can reuse a resolved primitive plan.
                        Chain::Application { nodes, primitive } => match primitive.get() {
                            Some(plan) if self.depth != 0 && plan.position == env.position => self
                                .primitive_builtin(
                                    env,
                                    plan.op,
                                    &mut &nodes[2..],
                                    n,
                                    plan.names.as_deref(),
                                ),
                            _ => self.apply(env, apply::View::Saved(nodes), n),
                        },
                    };
                }
                self.uncached_chain(env, n)
            }
            K::ForStatement => self.for_in(env, n),
            K::StringLiteral => self.string(env, n),
            K::RuleLiteral | K::RuleExpression => self.rule(env, n),
            K::IdentifierExpression | K::NullfixOperatorUse => self.emit_name(env, n),
            K::CaseExpression => self.case(env, n),
            K::CatchExpression => self.catch(env, n),
            K::IfExpression | K::PostfixIfExpression => self.conditional(env, n),
            K::ListExpression => self.list_literal(env, n),
            K::BracedStatementBlockExpression if product::record_literal(n) => self.record(env, n),
            _ => self.emit_value(env, n),
        }
    }

    // Literal construction, tuple storage and cloning the lexical scope
    // are unnecessary on the path through an application or operator.
    fn emit_value(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        match n.kind() {
            K::LambdaExpression => self.emit_lambda(env, n),
            K::YmListMarker => render::list_info(n).ok_or_else(|| unsupported(n)),
            K::IntegerLiteral => number(n).map(|v| Data::literal(Value::Num(v))),
            K::FloatLiteral => list::float(n).map(|v| Data::literal(Value::float(v))),
            K::SymbolExpression => identifier(n).map(|v| Data::Symbol(Tag::Symbol(v), None)),
            K::ParenthesizedExpression => {
                let mut xs = Vec::new();
                for child in n.children() {
                    xs.push(self.expr(env, &child)?);
                }
                Ok(Data::Tuple(xs.into()))
            }
            K::BracedStatementBlockExpression | K::IndentedStatementBlock => {
                self.block(env.clone(), n)
            }
            _ => Err(unsupported(n)),
        }
    }

    fn emit_lambda(&self, env: &Env, n: &Node) -> Check<Data> {
        lambda::validate(n)?;
        let mut closure = env.clone();
        if closure.numeric.is_some()
            && n.last_child()
                .is_some_and(|body| self.decisions.numbers.contains_key(&body))
        {
            // A generalized lambda has its own dictionary slots.
            closure.numeric = None;
        }
        Ok(Data::Lambda(Rc::new(closure), n.clone(), 0))
    }

    // Resolving a with scope, an escape or an ascription requires
    // temporary environments. Do not retain them on every cached call.
    fn uncached_chain(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        let mut nodes: smallvec::SmallVec<[Node; 2]> = n.children().collect();
        if nodes.last().is_some_and(|t| t.kind() == K::WithBodyTail) {
            let tail = nodes.pop().unwrap();
            return self.with_chain(env, n, nodes, &tail);
        }
        self.operator_chain(env, n, nodes, self.depth != 0)
    }

    // Only a chain ending in a with clause needs a second environment.
    fn with_chain(
        &mut self,
        env: &mut Env,
        n: &Node,
        nodes: smallvec::SmallVec<[Node; 2]>,
        tail: &Node,
    ) -> Check<Data> {
        use bindings::with_scope::Step;
        let plan = self.with_plan(env.position, tail, &|key| {
            !matches!(env.get(key), Some(Data::Computation(_)))
        })?;
        let mut local = env.clone();
        for step in &plan.steps {
            match step {
                Step::Value(item) => self.statement(&mut local, item)?,
                Step::Functions(group) => group.install(&mut local),
            }
        }
        plan.restore_locals(env, &mut local);
        self.operator_chain(&mut local, n, nodes, false)
    }

    fn operator_chain(
        &mut self,
        env: &mut Env,
        n: &Node,
        nodes: smallvec::SmallVec<[Node; 2]>,
        mut reusable: bool,
    ) -> Check<Data> {
        if let Some((op, end)) = index_prefix(&nodes) {
            let rhs = condition::parse_in(self.lib, self.link, end, n)?;
            let value = self.group(env, &rhs, n)?;
            return self.binary(Data::literal(Value::Num(0.into())), op, value, n, None);
        }
        if let Some((operand, ty)) = ascription(&nodes)? {
            let group = condition::parse_in(self.lib, self.link, operand, n)?;
            let value = self.group(env, &group, n)?;
            return self.expect(value, &ty, n);
        }
        if let Some(name) = labels::retry(n, &nodes) {
            reusable = false;
            if let Some(Data::Label(labels::Label::Retry(target))) = env.get(&name) {
                self.steps.push(Step::Jump(*target));
                return Ok(Data::Never(None));
            }
        }
        if nodes.last().is_some_and(|n| n.kind() == K::AssignmentTail) {
            return self.assign(env, n, &nodes);
        }
        if let Some((op, rest)) = nodes.split_first()
            && op.kind() == K::PrefixOperatorUse
            && let Some(mark) = spellings(&op.green())
                .next()
                .and_then(|(_, word)| self.lib.escapes.operations.get(word))
        {
            return self.escaped_group(env, n, op, mark, rest);
        }
        let group = condition::parse_in(self.lib, self.link, &nodes, n)?;
        if matches!(group, Group::Operand(_)) {
            if reusable {
                let chain = Rc::new(Chain::Application {
                    nodes: apply::Operands::new(nodes),
                    primitive: Default::default(),
                });
                self.chains.insert(n, chain.clone());
                let Chain::Application { nodes, .. } = &*chain else {
                    unreachable!()
                };
                return self.apply(env, apply::View::Saved(nodes), n);
            }
            return self.apply(env, apply::View::Plain(&nodes), n);
        }
        if reusable {
            // Bound the additional stack needed to save a left spine.
            if nodes.len() <= 64 {
                self.chains.insert(n, Rc::new(Chain::Group(group.save())));
            }
        }
        self.group(env, &group, n)
    }

    fn escaped_group(
        &mut self,
        env: &mut Env,
        n: &Node,
        op: &Node,
        mark: &crate::effect::Mark,
        rest: &[Node],
    ) -> Check<Data> {
        let (id, rest) = if let [id, arg, ..] = rest
            && arg.kind() == K::MlArgument
            && let Some(name) = labels::name(id)
        {
            let Data::Label(labels::Label::Return {
                mark: bound,
                id: to,
            }) = self.lookup(env, &name, id)?
            else {
                return Err(mismatch(id));
            };
            if bound != *mark {
                return Err(mismatch(id));
            }
            (to, &rest[1..])
        } else {
            (
                env.visible
                    .exit(mark)
                    .ok_or_else(|| self.lib.escapes.unhandled(mark, op))?,
                rest,
            )
        };
        let g = condition::parse_in(self.lib, self.link, rest, n)?;
        let value = self.group(env, &g, n)?;
        self.return_to(id, mark, value, op)
    }

    fn emit_name(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        if let Some((marker, k)) = &env.marker
            && marker == n
        {
            return Ok(k.clone());
        }
        let owned;
        let name = if let Some(name) = plain_identifier(n) {
            name
        } else {
            if let Some(name) = labels::name(n) {
                return self.lookup(env, &name, n);
            }
            let green = n.green();
            if let Some((K::SigilIdentifier, text)) = spellings(&green).next() {
                if let Some(name) = references::key(n) {
                    return self.lookup(env, &name, n);
                }
                let v = self.lookup(env, text, n)?;
                return self.read_reference(env, &v, n);
            }
            owned = identifier_text(n)?;
            if spellings(&green).count() != 1 {
                return Err(unsupported(n));
            }
            owned.as_ref()
        };
        match name {
            "true" | "false" => Ok(Data::literal(Value::Bit(name == "true"))),
            "ok" | "err" => {
                if let Some(x) = self.lookup_value(env, name, n)? {
                    return self.force_argument(env, x);
                }
                let resolved = self.types_at(n).resolve(n, None)?;
                if !resolved.is_some_and(|key| self.types.owner("result") == Some(key.owner)) {
                    return Err(error(n, Cause::Unknown(name.to_owned())));
                }
                Ok(Data::Symbol(
                    if name == "ok" {
                        Tag::Ok(None)
                    } else {
                        Tag::Err
                    },
                    None,
                ))
            }
            _ => {
                if let Some(value) = env.local_at(self, name, n) {
                    return self.force_argument(env, value);
                }
                if let Some(owner) = self.local_constructor(env.position, name, n)? {
                    return self.construct_shape(env, owner.to_owned(), &mut &[][..], n);
                }
                self.emit_nonlocal_name(env, name, n)
            }
        }
    }

    fn emit_nonlocal_name(&mut self, env: &mut Env, name: &str, n: &Node) -> Check<Data> {
        if let Some(value) = self.nonlocal_value(env, name, n)? {
            return self.force_argument(env, value);
        }
        if self.shapes.get(name).is_some_and(|s| s.ordered.is_empty()) {
            return self.construct_shape(env, name.to_owned(), &mut &[][..], n);
        }
        if self.lib.standard_entry
            && let Some(f) = dense::Function::lookup(name)
            && self.types_at(n).resolve(n, None)?.is_none()
        {
            return Ok(Data::Numeric(f));
        }
        let key = self
            .types_at(n)
            .resolve(n, None)?
            .ok_or_else(|| error(n, Cause::Unknown(name.to_owned())))?;
        Ok(Data::Symbol(Tag::Enum(key), None))
    }

    // Parsed and cached chains have the same shape. Walk either in place
    // so a cache hit needs no temporary boxes for the operator nodes.
    pub(super) fn group<N: AsRef<[Node]>, P: std::borrow::Borrow<Node>>(
        &mut self,
        env: &mut Env,
        g: &Tree<N, P>,
        site: &Node,
    ) -> Check<Data> {
        // This dispatcher stays on the stack for each nested operand.
        // Reserve only the selected operation's working space in its callee.
        match g {
            Tree::Negate(op, arg) => self.negated_group(env, site, op.borrow(), arg),
            Tree::Operand(xs) => self.apply(env, apply::View::Plain(xs.as_ref()), site),
            Tree::Prelude(..) | Tree::Declared { .. } => self.operator_call(env, site, g),
            Tree::Binary(Infix::Pipe, arg, callee) => self.piped_group(env, site, arg, callee),
            Tree::Binary(Infix::ShortCircuit { stop, close_right }, a, b) => {
                self.short_circuit_group(env, site, a, b, *stop, *close_right)
            }
            Tree::Binary(op, a, b) => self.binary_group(env, site, a, b, *op),
            Tree::Projection(op, arg) => self.projection_group(env, site, op.borrow(), arg),
            Tree::Not(arg) => self.not_group(env, site, arg),
        }
    }

    fn negated_group<N: AsRef<[Node]>, P: std::borrow::Borrow<Node>>(
        &mut self,
        env: &mut Env,
        site: &Node,
        op: &Node,
        arg: &Tree<N, P>,
    ) -> Check<Data> {
        if let Tree::Operand(nodes) = arg
            && let [n] = nodes.as_ref()
        {
            match n.kind() {
                K::IntegerLiteral => return Ok(Data::literal(Value::Num(-number(n)?))),
                K::FloatLiteral => {
                    return Ok(Data::literal(Value::float(-list::float(n)?)));
                }
                _ => {}
            }
        }
        // Multiplication by -1 also reverses the sign of floating zero.
        let value = self.group(env, arg, site)?;
        let minus_one = Data::literal(Value::Num((-1).into()));
        self.binary(minus_one, Infix::Mul, value, op, None)
    }

    fn operator_call<N: AsRef<[Node]>, P: std::borrow::Borrow<Node>>(
        &mut self,
        env: &mut Env,
        site: &Node,
        g: &Tree<N, P>,
    ) -> Check<Data> {
        let (op, mut callee, first, second) = match g {
            Tree::Prelude(op, first, second) => {
                let op = op.borrow();
                let (body, lazy) = self.lib.bodies.body(op).ok_or_else(|| unsupported(op))?;
                let body = if !lazy && let Some(c) = &mut self.cps {
                    c.infix_body(op, &body)
                } else {
                    body
                };
                let f = self.expr(&mut Env::default(), &body)?;
                if !lazy {
                    let f = self.pipe_call(env, f, first.as_ref(), site)?;
                    return self.pipe_call(
                        env,
                        f,
                        second.as_deref().ok_or_else(|| unsupported(op))?,
                        site,
                    );
                }
                (op, f, first.as_ref(), second.as_deref())
            }
            Tree::Declared {
                op,
                lazy,
                left,
                right,
            } => {
                let op = op.borrow();
                let green = op.green();
                let (_, word) = spellings(&green).next().ok_or_else(|| unsupported(op))?;
                let f = self.lookup(env, word, op)?;
                if !lazy {
                    let f = self.pipe_call(env, f, left.as_ref(), site)?;
                    return self.pipe_call(env, f, right.as_ref(), site);
                }
                (op, f, left.as_ref(), Some(right.as_ref()))
            }
            _ => unreachable!(),
        };
        let origin = Rc::new(env.clone());
        for operand in [Some(first), second].into_iter().flatten() {
            let thunk = Data::Thunk(origin.clone(), Rc::new(operand.save()), site.clone());
            callee = self.supply(env, callee, thunk, op)?;
        }
        Ok(callee)
    }

    fn piped_group<N: AsRef<[Node]>, P: std::borrow::Borrow<Node>>(
        &mut self,
        env: &mut Env,
        site: &Node,
        arg: &Tree<N, P>,
        callee: &Tree<N, P>,
    ) -> Check<Data> {
        // The same order and callback boundary as ordinary application.
        // A handler gets the unevaluated left operand.
        if let Tree::Operand(nodes) = callee
            && let [head] = nodes.as_ref()
            && head.kind() == K::IdentifierExpression
            && let name = identifier(head)?
            && let Some(mark) = self.lib.escapes.handlers.get(&name)
            && env.get(&name).is_none()
            && self.lookup_global(env, &name, head)?.is_none()
        {
            return self.handle(env, mark.clone(), None, site, false, |d, e| {
                d.group(e, arg, site)
            });
        }
        let f = self.group(env, callee, site)?;
        self.pipe_call(env, f, arg, site)
    }

    fn short_circuit_group<N: AsRef<[Node]>, P: std::borrow::Borrow<Node>>(
        &mut self,
        env: &mut Env,
        site: &Node,
        a: &Tree<N, P>,
        b: &Tree<N, P>,
        stop: bool,
        close_right: bool,
    ) -> Check<Data> {
        let left = self.condition(env, site, |d, e| d.group(e, a, site))?;
        // A single conditional jump skips the entire right operand,
        // including its side effects and nested handler.
        let bit = left.require(Base::Bool, site)?;
        let test = self.slot(bit);
        let gate = if stop {
            let inverted = Expr::Branch(
                Box::new(Expr::Read(test + 1)),
                Box::new(Expr::Literal(Value::Bit(false))),
                Box::new(Expr::Literal(Value::Bit(true))),
            );
            self.store(Base::Bool, inverted)
        } else {
            Data::Scalar(Base::Bool, Expr::Read(test + 1))
        };
        let skip = self.unless(gate, site)?;
        let right = if close_right {
            self.condition(env, site, |d, e| d.group(e, b, site))?
        } else {
            self.group(env, b, site)?
        };
        self.patch(skip);
        self.merge(skip, right, Data::literal(Value::Bit(stop)), site)
    }

    fn binary_group<N: AsRef<[Node]>, P: std::borrow::Borrow<Node>>(
        &mut self,
        env: &mut Env,
        site: &Node,
        a: &Tree<N, P>,
        b: &Tree<N, P>,
        op: Infix,
    ) -> Check<Data> {
        let operand = |d: &mut Self, env: &mut Env, g: &Tree<N, P>| {
            if op == Infix::Eq
                && let Tree::Operand(nodes) = g
                && let Some((tag, args)) = d.derived_error(nodes.as_ref(), "eq")
            {
                if let Some(c) = &mut d.cps {
                    c.error_value(nodes.as_ref(), cps::ErrorValue::Fields);
                }
                d.construct_variant(env, tag, &mut args.as_slice(), site)
            } else {
                d.group(env, g, site)
            }
        };
        let l = operand(self, env, a)?;
        let r = operand(self, env, b)?;
        self.infix_value(env, (l, r), op, site, b.start())
    }

    fn projection_group<N: AsRef<[Node]>, P: std::borrow::Borrow<Node>>(
        &mut self,
        env: &mut Env,
        site: &Node,
        op: &Node,
        arg: &Tree<N, P>,
    ) -> Check<Data> {
        let green = op.green();
        let (_, word) = spellings(&green).next().ok_or_else(|| unsupported(op))?;
        if let Some(f) = self.lookup_value(env, word, op)? {
            let value = self.group(env, arg, site)?;
            return self.supply(env, f, value, op);
        }
        let method = &self.lib.projections[word];
        let value = if let Tree::Operand(nodes) = arg
            && let Some(v) = self.error_operand(env, nodes.as_ref(), site)?
        {
            v
        } else {
            self.group(env, arg, site)?
        };
        self.project(env, value, method, &mut &[][..], op, None)
    }

    fn not_group<N: AsRef<[Node]>, P: std::borrow::Borrow<Node>>(
        &mut self,
        env: &mut Env,
        site: &Node,
        arg: &Tree<N, P>,
    ) -> Check<Data> {
        let bit = self.condition(env, site, |d, e| d.group(e, arg, site))?;
        let expr = Expr::Branch(
            Box::new(bit.require(Base::Bool, site)?),
            Box::new(Expr::Literal(Value::Bit(false))),
            Box::new(Expr::Literal(Value::Bit(true))),
        );
        Ok(self.store(Base::Bool, expr))
    }

    pub(super) fn infix_value(
        &mut self,
        env: &mut Env,
        (l, r): (Data, Data),
        op: Infix,
        site: &Node,
        pos: u32,
    ) -> Check<Data> {
        let selected = env
            .numeric
            .as_ref()
            .and_then(|m| m.operations.get(&pos).copied());
        if let Data::Record(Some(name), _) = &l
            && let Some(key) = op.method()
            && let Some(f) = self
                .methods
                .get(name, key)
                .filter(|f| f.visible_at(site, &self.attached.bands))
                .cloned()
        {
            if let Some(c) = &mut self.cps {
                c.operator(site, pos, Some(f.body.clone()));
            }
            let method = self.receiver(env, f, l, site)?;
            return self.supply(env, method, r, site);
        }
        self.source_binary((l, r), op, site, selected, (site, pos))
    }

    // The site of a partially applied arithmetic member precedes the
    // argument that resolves its dictionary. Keep it through saturation.
    pub(super) fn source_binary(
        &mut self,
        (l, r): (Data, Data),
        op: Infix,
        site: &Node,
        selected: Option<rows::arithmetic::Choice>,
        origin: (&Node, u32),
    ) -> Check<Data> {
        // Only direct evidence supplies a minimum before recursive
        // inputs have been solved (RegisterCalls.use_width).
        let selected = selected
            .filter(|s| s.direct || matches!((&l, &r), (Data::Scalar(..), Data::Scalar(..))))
            .map(|s| s.target);
        if let Some(c) = &mut self.cps {
            c.numeric_use(origin, &l, &r, selected);
        }
        if op == Infix::Eq
            && let Some(c) = &mut self.cps
        {
            let collection = l.is_sequence()
                || r.is_sequence()
                || matches!(l, Data::Variant(..) | Data::Symbol(..));
            let enclosing = std::mem::take(&mut c.comparison);
            let value = self.binary(l, op, r, site, selected);
            let c = self.cps.as_mut().unwrap();
            let mut comparison = std::mem::replace(&mut c.comparison, enclosing);
            let target = comparison.target.take();
            if collection {
                c.collection_use(origin, comparison);
            }
            c.operator(origin.0, origin.1, target);
            return value;
        }
        self.binary(l, op, r, site, selected)
    }

    pub(super) fn binary(
        &mut self,
        mut l: Data,
        op: Infix,
        mut r: Data,
        site: &Node,
        selected: Option<Base>,
    ) -> Check<Data> {
        if let (Data::Dense(a), Data::Dense(b)) = (&l, &r) {
            return self.dense_binary(*a, op, *b, site);
        }
        if op == Infix::Eq
            && matches!(l, Data::Symbol(..) | Data::Variant(..))
            && matches!(r, Data::Symbol(..) | Data::Variant(..))
        {
            return self.equal_variants(l, r, site);
        }
        if op == Infix::Eq && (l.is_sequence() || r.is_sequence()) {
            return self.equal_lists(l, r, site);
        }
        if matches!(op, Infix::Inclusive | Infix::HalfOpen) {
            let end = self.scalar_input(r, site).int(site)?;
            let end = if op == Infix::HalfOpen {
                Expr::Binary(
                    Op::Sub,
                    Box::new(end),
                    Box::new(Expr::Literal(Value::Num(1.into()))),
                )
            } else {
                end
            };
            return Ok(Data::Range(Rc::new(flow::Range {
                checked_start: None,
                edges: Some([
                    flow::Edge::Included,
                    if op == Infix::HalfOpen {
                        flow::Edge::Excluded
                    } else {
                        flow::Edge::Included
                    },
                ]),
                bounded: None,
                start: self.scalar_input(l, site).int(site)?,
                end: Some(end),
            })));
        }
        if op == Infix::Eq
            && let (Data::Record(Some(name), _), Data::Record(Some(other), _)) = (&l, &r)
            && name == other
            && let Some(body) = self.attached.equalities.get(name).cloned()
        {
            if let Some(c) = &mut self.cps {
                c.comparison.target = Some(body.expr.clone());
            }
            return self.apply_equality(&body, l, r);
        }
        if matches!(op, Infix::Add) {
            if let Data::Queue(from) = l {
                return self.append_shot(from, r, site);
            }
            if let Some(xs) = self.gather_children(&l, &r, None, site)? {
                return Ok(xs);
            }
            self.align_columns(&mut l, &mut r);
            if let (Data::Columns(a), Data::Columns(b)) = (&l, &r) {
                if a.shape != b.shape {
                    return self.append_items(&l, &r, site);
                }
                return Ok(Data::Columns(lists::Columns {
                    shape: a.shape.clone(),
                    slots: a
                        .iter()
                        .zip(b.iter())
                        .map(|(&a, &b)| self.append_list(a, b))
                        .collect(),
                }));
            }
            if matches!(
                (&l, &r),
                (Data::List(_) | Data::Segments(_), _)
                    | (_, Data::List(_) | Data::Segments(_))
                    | (Data::Sequence(_), Data::Columns(_))
                    | (Data::Columns(_), Data::Sequence(_))
            ) {
                return self.append_items(&l, &r, site);
            }
            if let (Data::Pending(a), Data::Pending(b)) = (&l, &r) {
                return self.delayed_binary(*a, *b, None, site);
            }
            if matches!(l, Data::Sequence(_)) || matches!(r, Data::Sequence(_)) {
                let (Data::Sequence(a), Data::Sequence(b)) =
                    (self.list_input(l), self.list_input(r))
                else {
                    return Err(mismatch(site));
                };
                return Ok(Data::Sequence(self.append_list(a, b)));
            }
        }
        let (a, x) = self.scalar_input(l, site).scalar(site)?;
        let (b, y) = self.scalar_input(r, site).scalar(site)?;
        if op == Infix::Eq && a.is_none() && b.is_none() && selected.is_none() {
            return Ok(self.equal_items(x, y));
        }
        let domain = match (a, b) {
            (Some(a), Some(b)) if a.below(b) => Some(b),
            (Some(a), Some(b)) if b.below(a) => Some(a),
            (Some(_), Some(_)) => return Err(mismatch(site)),
            _ if a.or(b) == Some(Base::Str) => Some(Base::Str),
            _ if op == Infix::Eq && a.or(b) == Some(Base::Bool) => Some(Base::Bool),
            _ => None,
        };
        // A shared demand may select a wider dictionary than these
        // two operands alone. Widen before the operation (not its result).
        let (domain, x) = match (domain, selected) {
            (Some(t), Some(w)) if t != w && t.below(w) => {
                (Some(w), Expr::Ascribe(Union::atom(w), Box::new(x)))
            }
            _ => (domain, x),
        };
        let (op, kind) = match (op, domain) {
            (Infix::Eq, Some(Base::Bool)) => {
                let bit = self.slot(y);
                let test = Expr::Read(bit + 1);
                let inverse = Expr::Branch(
                    Box::new(test.clone()),
                    Box::new(Expr::Literal(Value::Bit(false))),
                    Box::new(Expr::Literal(Value::Bit(true))),
                );
                return Ok(self.store(
                    Base::Bool,
                    Expr::Branch(Box::new(x), Box::new(test), Box::new(inverse)),
                ));
            }
            (Infix::Eq, Some(Base::Str)) => (Op::TextEq, Some(Base::Bool)),
            (Infix::Less, Some(Base::Str)) => (Op::TextLess, Some(Base::Bool)),
            (Infix::Greater, Some(Base::Str)) => (Op::TextGreater, Some(Base::Bool)),
            (Infix::Add, Some(Base::Str)) => (Op::Append, Some(Base::Str)),
            (_, Some(Base::Bool | Base::Str)) => return Err(mismatch(site)),
            (Infix::Eq, _) => (Op::Eq, Some(Base::Bool)),
            (Infix::Greater, _) => (Op::Greater, Some(Base::Bool)),
            (Infix::Less, _) => (Op::Less, Some(Base::Bool)),
            (Infix::Add, _) => (Op::Add, domain),
            (Infix::Sub, _) => (Op::Sub, domain),
            (Infix::Mul, _) => (Op::Mul, domain),
            (Infix::Div, _) => (
                Op::Div,
                domain.map(|t| if t == Base::Int { Base::Rat } else { t }),
            ),
            _ => return Err(unsupported(site)),
        };
        let expr = match (domain, selected) {
            // RegisterCalls.width_raise. For a deferred operand this is a
            // lower bound, not an ascription that could reject a float.
            (None, Some(w)) => Expr::Numeric(op, w, Box::new(x), Box::new(y)),
            _ => Expr::Binary(op, Box::new(x), Box::new(y)),
        };
        Ok(match kind {
            Some(t) => self.store(t, expr),
            None => self.inferred(expr),
        })
    }

    // Certify only the literal case already decoded by string().
    // Interpolations must observe the environment again.
    pub(super) fn fixed_string(&self, n: &Node) -> bool {
        matches!(
            self.strings.get(n).map(AsRef::as_ref),
            Some([Part::Text(_)])
        )
    }

    fn string(&mut self, env: &mut Env, n: &Node) -> Check<Data> {
        // Decode once per literal in a function. Interpolations retain
        // their syntax, so names, values and effects are always fresh.
        let decoded;
        let saved;
        let parts = if self.depth == 0 {
            decoded = super::super::format::parts(n).map_err(|err| unsupported(&err))?;
            decoded.as_slice()
        } else {
            let chunks = match self.strings.entry(n.clone()) {
                std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
                std::collections::hash_map::Entry::Vacant(e) => e.insert(
                    super::super::format::parts(n)
                        .map_err(|err| unsupported(&err))?
                        .into(),
                ),
            };
            saved = chunks.clone();
            &saved[..]
        };
        if let [Part::Text(s)] = parts {
            return Ok(Data::literal(Value::Text(s.clone())));
        }
        let mut rendered = Vec::with_capacity(parts.len());
        for part in parts.iter().cloned() {
            rendered.push(match part {
                Part::Text(t) => Expr::Literal(Value::Text(t)),
                Part::Value((x, fmt)) => {
                    use crate::recursive::branch::format::Kind;
                    let v = self.expr(env, &x)?;
                    if let Some(mut fmt) = fmt {
                        let value = match v {
                            Data::Scalar(_, e) | Data::Inferred(e, _) => e,
                            _ if fmt.integer() => return Err(mismatch(&x)),
                            _ => {
                                let mode = if matches!(fmt.kind, Kind::Debug) {
                                    Rendering::Debug
                                } else {
                                    Rendering::Display
                                };
                                let shown = self.render(&v, &x, mode)?;
                                fmt.kind = Kind::Display;
                                shown
                            }
                        };
                        Expr::Format(Box::new(fmt), Box::new(value))
                    } else {
                        self.render(&v, &x, Rendering::Display)?
                    }
                }
            })
        }
        let e = product::join(rendered.into_iter());
        if matches!(e, Expr::Literal(_)) {
            return Ok(Data::Scalar(Base::Str, e));
        }
        Ok(self.store(Base::Str, e))
    }

    fn construct_reference(
        &mut self,
        env: &mut Env,
        rest: &mut &[Node],
        site: &Node,
    ) -> Check<Data> {
        if let Some(c) = &mut self.cps
            && let Some(arg) = rest.first()
        {
            c.reference(arg);
        }
        let record = self.argument(env, rest, site)?;
        references::from_record(record, site)
    }

    // Keep path resolution off the recursive stack of unqualified calls.
    fn qualified_head(
        &mut self,
        env: &mut Env,
        first: &Node,
        name: String,
        tail: &mut &[Node],
        site: &Node,
    ) -> Check<Data> {
        let mut rest = *tail;
        let first_tail = &rest[0];
        let n = rest.iter().take_while(|t| t.kind() == K::PathTail).count();
        let (name, leaf) = linked::member(name, rest[0].clone(), rest[1..n].iter().cloned())?;
        let path = identifier(&leaf)?;
        rest = &rest[n..];
        self.load_library(&name)?;
        // A lexical module was already handled by the caller.
        let value = if let Some(member) = self.result_implementation(env, first) {
            member.clone()
        } else if self.lib.reference_export(&name, &path) {
            self.construct_reference(env, &mut rest, site)?
        } else if let Some(key) = self.library_structure(&name, &path, site) {
            self.construct_shape(env, key, &mut rest, site)?
        } else if let Some(value) = self.qualified(&name, &path, first) {
            value.clone()
        } else if name == "float" && path == "pi" {
            Data::Scalar(
                Base::Float,
                Expr::Literal(Value::float(std::f64::consts::PI)),
            )
        } else if name == "builtin"
            && path == "list_view_raw"
            && self.types.owner(lists::VIEW).is_some()
        {
            let xs = self.argument(env, &mut rest, site)?;
            Data::ListView(Rc::new(self.view_input(xs, site)?))
        } else if name == "builtin" && path == "defer_text" {
            let build = self.argument(env, &mut rest, site)?;
            self.defer_text(env, build, site)?
        } else if name == "builtin" && path == "length" {
            let xs = self.argument(env, &mut rest, site)?;
            let length = match self.list_input(xs) {
                Data::Sequence(i) => self.list_length(i),
                Data::Columns(cols) => {
                    self.list_length(*cols.first().ok_or_else(|| mismatch(site))?)
                }
                Data::Packed(xs) => xs.len(),
                Data::Segments(xs) => lists::segments_length(&xs),
                Data::List(xs) => Expr::Literal(Value::Num(xs.len().into())),
                _ => return Err(mismatch(site)),
            };
            Data::Scalar(Base::Int, length)
        } else if name == "builtin"
            && let Some((owner, parse)) = self.json_primitive(&path, first)
        {
            let arg = self.argument(env, &mut rest, site)?;
            self.json_call(owner, parse, arg, site)?
        } else if name == "builtin"
            && let Some(op) = self.resolve_primitive(&path, first)
        {
            let value = self.primitive_builtin(env, op, &mut rest, site, None)?;
            // Only after normal path resolution and full consumption.
            // A subexpression, receiver selection or trailing application
            // must still go through the whole application on its next use.
            if n == 1
                && rest.is_empty()
                && self.depth != 0
                && let Some(chain) = self.chains.get(site)
                && let Chain::Application { nodes, primitive } = &*chain
                && nodes.first() == Some(first)
                && nodes.len() == tail.len() + 1
                && tail[1..].iter().all(|n| n.kind() == K::MlArgument)
            {
                primitive.get_or_init(|| {
                    Box::new(PrimitivePlan {
                        position: env.position,
                        op,
                        names: tail[1..]
                            .iter()
                            .map(|arg| NameArgument::read(self, arg))
                            .collect(),
                    })
                });
            }
            value
        } else if let Some(spec) = self
            .effects
            .catalog
            .method(&name, &path, first)
            .or_else(|| self.effects.catalog.helper(&name, &path, first))
        {
            spec
        } else if name == "result" && matches!(path.as_str(), "ok" | "err") {
            Data::Symbol(
                if path == "ok" {
                    Tag::Ok(None)
                } else {
                    Tag::Err
                },
                None,
            )
        } else if let Some(owner) = self.types_at(first).family(&name, first)?
            && !self
                .effects
                .catalog
                .reference_operation(&name, &path, first)
        {
            let key = self
                .types
                .constructor(owner, &path)
                .ok_or_else(|| error(first_tail, Cause::Unknown(path)))?;
            Data::Symbol(Tag::Enum(key), None)
        } else if let Some(id) = self.effects.catalog.operation(&name, &path, first)? {
            let nullary = self.effects.catalog.nullary(id);
            if nullary && rest.first().is_some_and(|node| node.kind() == K::FieldTail) {
                // A method receiver is a value, e.g. E::empty.throw.
                Data::Symbol(Tag::Error(id), None)
            } else if rest.is_empty() && self.effects.catalog.monomorphic_unit_value(id) {
                Data::Operation(id, name.into(), first.clone())
            } else {
                let value = if nullary && rest.is_empty() {
                    Data::unit()
                } else {
                    self.argument(env, &mut rest, site)?
                };
                self.perform(env, id, value, first)?
            }
        } else if let Some(mark) = self.lib.exit_operation(&name, &path) {
            let id = env
                .visible
                .exit(mark)
                .ok_or_else(|| self.lib.escapes.unhandled(mark, first))?;
            let value = self.argument(env, &mut rest, site)?;
            self.return_to(id, mark, value, first)?
        } else if !rest.is_empty()
            && let Some(mark) = self.lib.escapes.handlers.get(&path)
            && self
                .lib
                .exports
                .acts
                .get(&name)
                .is_some_and(|a| a.handlers.contains_key(&path))
        {
            let (binder, body, used) = labels::receiver(rest)?;
            rest = &rest[used..];
            self.sub(env, mark.clone(), binder, &body)?
        } else if super::super::prelude::Module::values(&name).is_some() {
            return Err(error(&leaf, Cause::Unknown(path)));
        } else if n > 1 {
            return Err(unsupported(&leaf));
        } else {
            let arg = self.argument(env, &mut rest, site)?;
            let e = self.scalar_input(arg, site).require(Base::Str, site)?;
            match (name.as_str(), path.as_str()) {
                ("builtin", "abort") => {
                    Data::Never(Some(self.push(Expr::Abort(Box::new(e)), Event::Private)))
                }
                _ => return Err(unsupported(site)),
            }
        };
        *tail = rest;
        Ok(value)
    }

    // A lone identifier has neither a receiver region nor an argument
    // list. Its value, effect visibility and representation remain local
    // to this invocation, even when the grouping came from the cache.
    fn apply(&mut self, env: &mut Env, view: apply::View<'_>, site: &Node) -> Check<Data> {
        let nodes = view.nodes();
        if let [first] = nodes
            && first.kind() == K::IdentifierExpression
        {
            return self.apply_identifier(env, first, site);
        }
        // A lone operand has no tail, receiver or head arguments.
        // Nullfix operators can still transfer control to a loop.
        if let [first] = nodes
            && !matches!(first.kind(), K::NullfixOperatorUse | K::FieldTail)
        {
            return self
                .expr(env, first)
                .and_then(|value| self.constructor_payload(env, value, &mut &[][..], site));
        }
        self.apply_chain(env, view, site)
    }

    fn apply_identifier(&mut self, env: &mut Env, first: &Node, site: &Node) -> Check<Data> {
        if let Some(mark) = self.bare_return(env.position, first, |name| {
            env.get(name).is_some() || env.marker.as_ref().is_some_and(|(node, _)| node == first)
        }) {
            let id = env
                .visible
                .exit(&mark)
                .ok_or_else(|| self.lib.escapes.unhandled(&mark, first))?;
            return self.return_to(id, &mark, Data::unit(), first);
        }
        let mut value = self.emit_name(env, first)?;
        self.apply_representation(env, first, &mut value);
        self.constructor_payload(env, value, &mut &[][..], site)
    }

    // The caller stays on the stack through every argument. Join the
    // tail results before propagating their common diagnostic.
    fn apply_chain(&mut self, env: &mut Env, view: apply::View<'_>, site: &Node) -> Check<Data> {
        let nodes = view.nodes();
        let Some((first, rest)) = nodes.split_first() else {
            return Err(unsupported(site));
        };
        if first.kind() == K::NullfixOperatorUse
            && let Some((_, op)) = spellings(&first.green()).next()
            && self.is_loop_transfer(env, first, op)?
        {
            return self.loop_transfer(env, first, rest, site, op);
        }
        let mut receivers = self.receivers(env, nodes)?;
        let (mut v, mut rest) = self.application_head(env, nodes, first, rest, site)?;
        if let Data::Constructor(key, prior) = &v {
            self.prepare_constructor(*key, prior.len(), rest)?;
        }
        while let Some(t) = rest.first() {
            if let Data::Handler(spec, bound) = &v
                && matches!(
                    t.kind(),
                    K::CallTail | K::MlArgument | K::ColonApplicationTail
                )
            {
                v = self.invoke_handler(env, spec.clone(), bound.clone(), &mut rest, t)?;
                continue;
            }
            v = match t.kind() {
                K::CallTail | K::MlArgument | K::ColonApplicationTail => {
                    // Only the suffix of this exact application owns a row.
                    let arg = if rest.len() < nodes.len() && nodes[nodes.len() - rest.len()] == *t {
                        view.at(nodes.len() - rest.len())
                    } else {
                        apply::Site::fresh(t)
                    };
                    rest = &rest[1..];
                    if t.kind() == K::CallTail {
                        self.c_call_at(env, v, arg)
                    } else {
                        self.single_argument(env, v, arg.single()?, t)
                    }
                }
                K::IndexTail => {
                    rest = &rest[1..];
                    self.index_tail(env, v, t, &mut rest, receivers.last())
                }
                K::SuffixOperatorUse => {
                    rest = &rest[1..];
                    self.open_range(v, t)
                }
                K::ProjectionTupleTail | K::ProjectionRecordTail => {
                    rest = &rest[1..];
                    self.projection_product(env, v, t)
                }
                K::FieldTail => self.select_tail(env, v, t, &mut receivers, &mut rest),
                _ => Err(unsupported(t)),
            }?;
        }
        Ok(v)
    }

    fn is_loop_transfer(&self, env: &Env, first: &Node, op: &str) -> Check<bool> {
        Ok(env.get(op).is_none() && self.lookup_global(env, op, first)?.is_none())
    }

    fn prepare_constructor(
        &mut self,
        key: crate::effect::nominal::Key,
        prior: usize,
        rest: &[Node],
    ) -> Check<()> {
        // Identify a saturated constructor before lowering any of its
        // arguments. The first arm may itself construct recursive children.
        if let Some(last) = rest.last()
            && rest.iter().all(|arg| arg.kind() == K::MlArgument)
        {
            let shape = &self.shapes[&self.attached.variants[&Tag::Enum(key)]];
            let arity = if shape.positional {
                shape.ordered.len()
            } else {
                1
            };
            if prior + rest.len() == arity {
                self.recursive_constructor(TreeFamily::Enum(key.owner), last)?;
            }
        }
        Ok(())
    }

    fn loop_transfer(
        &mut self,
        env: &mut Env,
        first: &Node,
        mut rest: &[Node],
        site: &Node,
        op: &str,
    ) -> Check<Data> {
        let label = if rest.is_empty() {
            if env.loop_label.is_none()
                && let Some(&(id, _)) = self.loops.as_ref().and_then(|s| s.operation(op))
            {
                return self.perform(env, id, Data::unit(), first);
            }
            env.loop_label
                .ok_or_else(|| error(first, Cause::UnhandledLabel(op.into())))?
        } else {
            let Data::Label(labels::Label::Loop(label)) = self.argument(env, &mut rest, site)?
            else {
                return Err(mismatch(site));
            };
            if !rest.is_empty() {
                return Err(unsupported(site));
            }
            label
        };
        self.transfer(label, op, first)
    }

    fn open_range(&mut self, v: Data, t: &Node) -> Check<Data> {
        let mut start = self.scalar_input(v, t).int(t)?;
        let first = match spellings(&t.green()).next().map(|(_, word)| word) {
            Some("..") => flow::Edge::Included,
            Some("<..") => {
                start = flow::increment(start);
                flow::Edge::Excluded
            }
            _ => return Err(unsupported(t)),
        };
        Ok(Data::Range(Rc::new(flow::Range {
            checked_start: None,
            edges: Some([first, flow::Edge::Unbounded]),
            start,
            end: None,
            bounded: None,
        })))
    }

    fn select_tail(
        &mut self,
        env: &mut Env,
        mut v: Data,
        t: &Node,
        receivers: &mut Vec<effects::Receiver>,
        rest: &mut &[Node],
    ) -> Check<Data> {
        // Load the stored fields of one applied declaration. A shared
        // field name alone cannot identify the owner of a choice.
        if let Data::Choice(slot) = v
            && self.effects.closure_bodies(slot).is_some_and(|mut arms| {
                let Some(name) = arms.next().and_then(|row| self.applied_record_name(row)) else {
                    return false;
                };
                arms.all(|row| matches!(row, Data::Record(Some(other), _) if other == name))
            })
        {
            v = self.dispatch(slot, t, |_, row| Ok(row))?;
        }
        self.apply_representation(env, t, &mut v);
        let receiver = if receivers.last().is_some_and(|r| r.tail == rest.len()) {
            receivers.pop()
        } else {
            None
        };
        *rest = &rest[1..];
        if let Some(i) = product::index(t) {
            return match &v {
                Data::Tuple(items) => items.get(i),
                Data::Record(Some(owner), fields) if self.bundled.visible(owner, t) => self
                    .shapes
                    .get(owner)
                    .and_then(|shape| shape.positional_field(i))
                    .and_then(|(key, _)| fields.get(key)),
                _ => None,
            }
            .cloned()
            .ok_or_else(|| mismatch(t));
        }
        // Borrow the spelling through lookup. Keep the original tail for
        // method evidence and for diagnostics that need token offsets.
        let green = t.green();
        let key = identifier_token(&green, K::FieldTail).ok_or_else(|| unsupported(t))?;
        self.project(env, v, key, rest, t, receiver)
    }

    // Keep the key and index temporaries off the recursive call path
    // through ordinary applications, including nested fold callbacks.
    fn index_tail(
        &mut self,
        env: &mut Env,
        value: Data,
        tail: &Node,
        rest: &mut &[Node],
        receiver: Option<&effects::Receiver>,
    ) -> Check<Data> {
        let key = single(&one(tail, K::IndexItem)?)?;
        if let Data::Record(_, fields) = &value
            && !self.decisions.keyed_plans.contains(tail)
            && let Some(field) = fields.get("index")
        {
            self.single_argument(env, field.clone(), key, tail)
        } else {
            let index = self.expr(env, &key)?;
            if let Data::Columns(cols) = &value
                && !matches!(index, Data::Range(_))
                && !index.is_sequence()
                && let Some((field, more)) = rest.split_first()
                && field.kind() == K::FieldTail
                && !receiver.is_some_and(|r| r.tail == rest.len())
                && let Some(part) = self.indexed_part(cols, field)
            {
                let index = self.scalar_input(index, &key).int(&key)?;
                let slot = self.slot(index);
                let result = part.read(self, slot, tail)?;
                if matches!(cols.shape, lists::RowShape::Record(..))
                    && let Some(facts) = &mut self.cps
                {
                    facts.select(field, cps::Selection::Field);
                }
                *rest = more;
                return Ok(result);
            }
            self.index_value(env, value, index, tail, &key)
        }
    }

    // Match only a plain product selection. A preselected conversion,
    // dictionary, formatting role or reference needs the whole receiver.
    fn indexed_part<'a>(
        &self,
        cols: &'a lists::Columns,
        field: &Node,
    ) -> Option<lists::ColumnView<'a>> {
        use lists::RowShape;
        match &cols.shape {
            RowShape::Tuple(items) => {
                let i = product::index(field)?;
                let part = items.get(i)?;
                let offset = items[..i].iter().map(RowShape::width).sum();
                cols.flat_part(offset, part)
            }
            RowShape::Record(owner, fields)
                if owner.as_deref() != Some(references::OWNER)
                    && self.named_fields_visible(owner.as_deref(), field)
                    && !self.decisions.receiver_plans.contains_key(field)
                    && !self.decisions.keyed_plans.contains(field)
                    && !self.decisions.display_plans.contains(field) =>
            {
                let green = field.green();
                let name = identifier_token(&green, K::FieldTail)?;
                let mut offset = 0;
                for (label, part) in fields.iter() {
                    if label == name {
                        return cols.flat_part(offset, part);
                    }
                    offset += part.width();
                }
                None
            }
            _ => None,
        }
    }

    fn named_fields_visible(&self, owner: Option<&str>, site: &Node) -> bool {
        owner.is_none_or(|name| {
            self.bundled.visible(name, site) && !self.shapes.get(name).is_some_and(|s| s.positional)
        })
    }

    // Finish resolving the head before descending into arguments. Otherwise
    // every nested callback keeps the name and constructor work on its stack.
    fn application_head<'a>(
        &mut self,
        env: &mut Env,
        nodes: &'a [Node],
        first: &Node,
        mut rest: &'a [Node],
        site: &Node,
    ) -> Check<(Data, &'a [Node])> {
        let v = if !self.attached.sums.is_empty()
            && let Some(dot) = nodes.iter().position(|n| n.kind() == K::FieldTail)
            && let Some((tag, args)) = self.derived_error(
                &nodes[..dot],
                identifier_token(&nodes[dot].green(), K::FieldTail).unwrap_or_default(),
            ) {
            if let Some(c) = &mut self.cps {
                c.error_value(&nodes[..dot], cps::ErrorValue::Fields);
            }
            rest = &nodes[dot..];
            self.construct_variant(env, tag, &mut args.as_slice(), site)?
        } else if first.kind() == K::IdentifierExpression
            && !rest.is_empty()
            && let Some(head) = application_name(first)?
        {
            let name = head.as_ref();
            if rest[0].kind() == K::PathTail {
                let n = rest.iter().take_while(|t| t.kind() == K::PathTail).count();
                if let Some(key) = self.linked_path_key(env.position, name, first, &rest[..n])? {
                    rest = &rest[n..];
                    if key == super::super::prelude::REFERENCE_KEY {
                        self.construct_reference(env, &mut rest, site)?
                    } else if let Some(owner) = self.link.and_then(|link| link.structure(&key)) {
                        self.construct_shape(env, owner.to_owned(), &mut rest, site)?
                    } else {
                        self.linked_value(&key).cloned().ok_or_else(|| {
                            error(first, Cause::BeforeInitialization(head.into_owned()))
                        })?
                    }
                } else {
                    self.qualified_head(env, first, head.into_owned(), &mut rest, site)?
                }
            } else if let Some(local) = env.get(name) {
                // A local shadows all the constructor and handler cases below.
                // Sigils, markers and literals still need ordinary emission.
                if matches!(head, std::borrow::Cow::Borrowed(_))
                    && !matches!(name, "true" | "false")
                    && env.marker.as_ref().is_none_or(|(site, _)| site != first)
                {
                    let value = env.selected_local(self, local, first);
                    self.force_argument(env, value)?
                } else {
                    self.expr(env, first)?
                }
            } else if let Some(link) = self.link
                && link.imports_reference(env.position, name, first)?
            {
                self.construct_reference(env, &mut rest, site)?
            } else if let Some(owner) = self.local_constructor(env.position, name, first)? {
                self.construct_shape(env, owner.to_owned(), &mut rest, site)?
            } else if let Some(mark) = self.lib.escapes.handlers.get(name)
                && self.lookup_global(env, name, first)?.is_none()
                && matches!(
                    rest[0].kind(),
                    K::MlArgument | K::CallTail | K::ColonApplicationTail
                )
            {
                let (binder, body, used) = labels::receiver(rest)?;
                rest = &rest[used..];
                self.sub(env, mark.clone(), binder, &body)?
            } else if name == "ref"
                && self.lib.standard_entry
                && !self.shapes.contains_key(name)
                && self.lookup_global(env, name, first)?.is_none()
            {
                self.construct_reference(env, &mut rest, site)?
            } else if self.shapes.contains_key(name)
                && self.lookup_global(env, name, first)?.is_none()
            {
                self.construct_shape(env, head.into_owned(), &mut rest, site)?
            } else if matches!(head, std::borrow::Cow::Borrowed(_))
                && !matches!(name, "true" | "false" | "ok" | "err")
                && env.marker.as_ref().is_none_or(|(site, _)| site != first)
            {
                // The local and constructor lookups above both missed.
                // Finish the head at its own site, including casts and CPS capture.
                let value = self.emit_nonlocal_name(env, name, first)?;
                self.finish_expression(env, first, value)?
            } else {
                self.expr(env, first)?
            }
        } else {
            self.expr(env, first)?
        };
        let value = self.constructor_payload(env, v, &mut rest, site)?;
        Ok((value, rest))
    }

    fn constructor_payload(
        &mut self,
        env: &mut Env,
        value: Data,
        rest: &mut &[Node],
        site: &Node,
    ) -> Check<Data> {
        // Qualified and glob-imported names refer to the same checked
        // constructor. Collect a closed payload before ordinary application.
        if let Data::Symbol(tag @ Tag::Enum(_), None) = &value
            && self.attached.variants.contains_key(tag)
        {
            return self.construct_variant(env, tag.clone(), rest, site);
        }
        Ok(value)
    }

    fn projection_product(&mut self, env: &mut Env, receiver: Data, tail: &Node) -> Check<Data> {
        let entries = product::projection_entries(tail)?;
        let mut tuple = Vec::new();
        let mut record = Fields::new();
        for entry in entries {
            // The receiver has already run. A member may consume its call
            // tail itself (e.g. ref.get), so only call a remaining suffix.
            let mut suffix = entry.call.as_slice();
            let mut value = self.project(
                env,
                receiver.clone(),
                &entry.member,
                &mut suffix,
                &entry.site,
                None,
            )?;
            if let [call] = suffix {
                value = self.c_call(env, value, call)?;
            }
            if let Some(label) = entry.label {
                // Every selector runs, even when its output is hidden.
                record.entry(label).or_insert(value);
            } else {
                tuple.push(value);
            }
        }
        Ok(if tail.kind() == K::ProjectionRecordTail {
            Data::Record(None, Rc::new(record))
        } else if tuple.is_empty() {
            Data::unit()
        } else {
            Data::Tuple(tuple.into())
        })
    }

    fn project(
        &mut self,
        env: &mut Env,
        mut v: Data,
        key: &str,
        rest: &mut &[Node],
        t: &Node,
        receiver: Option<effects::Receiver>,
    ) -> Check<Data> {
        if let Some(name) = self.decisions.receiver_plans.get(t).cloned() {
            v = self.enter_inferred(v, &rows::Expected::Name(name), false, t)?;
        }
        if let Data::Variant(i, ref origin) = v
            && self.tree_record_id(&v).is_some()
        {
            v = self.dispatch_variant(i, origin.clone(), t, |_, record| Ok(record))?;
        }
        if v.is_reference() && matches!(key, "run" | "update") {
            if let Some(c) = &mut self.cps {
                c.select(t, cps::Selection::RunReference);
            }
            return Ok(Data::ReferenceRun(Rc::new(v)));
        }
        if v.is_reference() && key == "get" {
            if let Some(c) = &mut self.cps {
                c.select(t, cps::Selection::ReadReference);
            }
            // Fuse an immediate unit call. Otherwise retain the reference,
            // including its identity and latent row, until application.
            if let Some((call, tail)) = rest.split_first()
                && call.kind() == K::CallTail
                && call.first_child().is_none()
            {
                *rest = tail;
                return self.read_reference(env, &v, t);
            }
            return Ok(Data::ReferenceGet(Rc::new(v)));
        }
        enum Member {
            Label(labels::Label),
            Field(Data),
            Function(Rc<bindings::Definition>),
            Attached,
            Fold,
            Default(Data),
            Index,
            Arithmetic(Arithmetic),
            Throw,
            Show,
            Debug,
        }
        // A polymorphic body selected a formatting role before its receiver was
        // specialized. A field of a later actual cannot replace that role.
        let display = self.decisions.display_plans.contains(t);
        let unary = self
            .attached
            .signature(key, t)
            .filter(|(s, _)| s.unary.is_some())
            .map(|(_, c)| (c.ordinary.is_some() || c.receiver_input, c.projected_pair));
        let standard_debug = |d: &Self| d.lib.standard_entry && d.has_debug(&v);
        let member = if self.decisions.keyed_plans.contains(t) {
            if self.attached.has(key, t) {
                Some(Member::Attached)
            } else {
                Some(Member::Index)
            }
        } else if display && key == "show" {
            Some(Member::Show)
        } else if display && key == "debug" {
            standard_debug(self).then_some(Member::Debug)
        } else if display {
            self.open_method(key, t).cloned().map(Member::Function)
        } else if let Data::Label(label) = &v {
            Some(Member::Label(label.clone()))
        } else if let Data::Record(owner, fields) = &v
            && self.named_fields_visible(owner.as_deref(), t)
            && let Some(x) = fields.get(key)
        {
            if matches!(x, Data::Optional(_)) {
                return Err(mismatch(t));
            }
            Some(Member::Field(x.clone()))
        } else if key == "fold"
            && let Data::Record(Some(owner), _) = &v
            && self.attached.ambiguous_fold(owner)
        {
            return Err(error(t, Cause::Ambiguous("Fold".into())));
        } else if let Some(ty) = self.companion(&v)?
            && let Some(f) = self.methods.get(ty, key)
            && f.visible_at(t, &self.attached.bands)
        {
            Some(Member::Function(f.clone()))
        } else if let Some(path) = self.fold_default(key, t) {
            // Imported fields can be opaque during row inference. A scalar
            // list register rules out concatenation once specialized. Leave
            // unpinned empties on the path chosen by the type checker.
            if path == "std::data::list::sum"
                && let Data::Sequence(i) = &v
                && !self.unpinned_empty(*i)
                && let Some(f) = self.open_method(key, t)
            {
                Some(Member::Function(f.clone()))
            } else if let Some(f) = self.scalar_method(&v, key)? {
                Some(Member::Function(f))
            } else {
                let (module, _) = path.rsplit_once("::").ok_or_else(|| unsupported(t))?;
                self.load_library(module)?;
                Some(Member::Default(
                    self.bundled
                        .imported(path)
                        .ok_or_else(|| unsupported(t))?
                        .clone(),
                ))
            }
        } else if self.attached.fold_method(key, t) {
            Some(Member::Fold)
        } else if self.attached.index_method(key, t) {
            Some(Member::Index)
        } else if let Some(op) = self.attached.arithmetic(key, t) {
            Some(Member::Arithmetic(op))
        } else if unary.is_some() || self.attached.has(key, t) && self.attached.keyed_receiver(&v) {
            Some(Member::Attached)
        } else if key == "throw"
            && matches!(
                v,
                Data::Variant(..) | Data::Symbol(Tag::Error(_), ..) | Data::Never(_)
            )
        {
            Some(Member::Throw)
        } else if key == "debug" && standard_debug(self) {
            Some(Member::Debug)
        } else if key == "show" {
            Some(Member::Show)
        } else if let Some(f) = self.open_method(key, t) {
            Some(Member::Function(f.clone()))
        } else {
            self.scalar_method(&v, key)?.map(Member::Function)
        };
        if let Some(r) = receiver {
            if self.decisions.method_plans.contains_key(t) {
                return self.end_receiver(env, r, false, v, t);
            }
            v = self.end_receiver(env, r, member.is_some(), v, t)?;
            if member.is_none() {
                return Ok(v);
            }
        }
        // Retain the dot as the source occurrence, even if its key is
        // supplied by a later expression. Only lists use intrinsic indexing.
        let member = match member {
            Some(Member::Index) if self.attached.keyed_receiver(&v) => Some(Member::Attached),
            other => other,
        };
        if let Some(facts) = &mut self.cps {
            let target = match &member {
                Some(Member::Index) => Some(cps::Selection::ListIndex),
                Some(Member::Field(_)) => Some(cps::Selection::Field),
                Some(Member::Label(_)) => Some(cps::Selection::Label),
                Some(Member::Arithmetic(op)) => Some(cps::Selection::Arithmetic(*op)),
                Some(Member::Default(_)) => {
                    if let Data::Record(Some(owner), _) = &v
                        && self.methods.get(owner, "fold").is_some()
                    {
                        facts.dynamic_traversal(t);
                    }
                    self.lib
                        .fold_default(key)
                        .map(|key| cps::Selection::Default(key.to_owned()))
                }
                // A polymorphic site can visit a list and another Fold.
                // Both lower to the same traversal on the register machine.
                Some(Member::Function(f))
                    if key == "map"
                        && f.body.ancestors().last().as_ref()
                            == self.bundled.loaded.get(text::LIST)
                        && self.lib.fold_default(key).is_some() =>
                {
                    self.lib
                        .fold_default(key)
                        .map(|path| cps::Selection::Default(path.to_owned()))
                }
                Some(Member::Function(f)) => Some(cps::Selection::Method(f.body.clone())),
                Some(Member::Attached) | None => None,
                _ => Some(cps::Selection::Other),
            };
            if let Some(target) = target {
                facts.select(t, target);
            }
        }
        match member.ok_or_else(|| {
            let scalar = match &v {
                Data::Scalar(base, _) => Some(*base),
                _ => None,
            };
            missing_projection(t, key, scalar.map(Base::name))
        })? {
            Member::Label(labels::Label::Return { mark, id }) => {
                if self.lib.escapes.operations.get(key) != Some(&mark) {
                    return Err(error(t, Cause::Unknown(key.into())));
                }
                let value = self.argument(env, rest, t)?;
                self.return_to(id, &mark, value, t)
            }
            Member::Label(labels::Label::Loop(targets)) => self.transfer(targets, key, t),
            Member::Label(labels::Label::Retry(_) | labels::Label::Iteration(_)) => {
                Err(unsupported(t))
            }
            Member::Field(x) => Ok(x),
            Member::Function(f) => self.receiver(env, f, v, t),
            Member::Arithmetic(op) => {
                let selected = env.numeric.as_ref().and_then(|m| {
                    m.operations
                        .get(&u32::from(t.text_range().start()))
                        .copied()
                });
                let evidence = ArithmeticEvidence {
                    selected,
                    origin: t.clone(),
                };
                Ok(Data::Arithmetic(op, Rc::new(v), evidence))
            }
            Member::Index => Ok(Data::Keyed(Rc::new(v), attached::PendingInput::Index)),
            Member::Default(callee) => self.supply(env, callee, v, t),
            Member::Fold => {
                match &v {
                    Data::Sequence(_)
                    | Data::Columns(_)
                    | Data::Packed(_)
                    | Data::List(_)
                    | Data::Segments(_)
                    | Data::Range(_)
                    | Data::Pending(_) => (),
                    Data::Record(Some(name), _) => {
                        self.attached.projections(name, t)?;
                    }
                    _ => return Err(mismatch(t)),
                }
                Ok(Data::Fold(Rc::new(fold::Partial {
                    source: v,
                    seed: None,
                })))
            }
            Member::Attached => {
                let pending = match unary {
                    Some((_, true)) => attached::PendingInput::Pair(t.clone(), None),
                    Some((true, _)) => attached::PendingInput::Argument(t.clone()),
                    Some(_) => {
                        return self.call_unary(
                            apply::CallScope::direct(env),
                            v,
                            key,
                            attached::UnaryArgs::None,
                            t,
                            t,
                        );
                    }
                    None => attached::PendingInput::Key(t.clone(), None),
                };
                Ok(Data::Keyed(Rc::new(v), pending))
            }
            Member::Throw => self.throw_error(env, v, t),
            // This is the standard Display fallback, reached only after
            // field and companion lookup. Functions have no default Display.
            Member::Show if v.callable() => {
                let label = tokens(t)
                    .find(|x| x.kind() == K::Identifier)
                    .ok_or_else(|| unsupported(t))?;
                let mut issue = error(t, Cause::UnresolvedMethod(key.into()));
                issue.range =
                    usize::from(label.text_range().start())..usize::from(label.text_range().end());
                Err(issue)
            }
            Member::Debug => self.debug(&v, t),
            Member::Show => {
                let display = self.render(&v, t, Rendering::Display)?;
                Ok(self.store(Base::Str, display))
            }
        }
    }
}

#[cfg(test)]
mod demand;
