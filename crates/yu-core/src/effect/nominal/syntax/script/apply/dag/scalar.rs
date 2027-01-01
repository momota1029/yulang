//! ScalarCheckDAG and MixedProduct. The first expansion stays in the
//! program for the ordinary solver and instruction checks. On later
//! checks preserve argument leaves and allocate distinct private cells.
use super::*;

use crate::recursive::branch::primitive::Op as Primitive;

mod origin;
use origin::Origin;

#[derive(Clone, Copy)]
enum Source {
    Input(usize),
    Cell(usize),
}

pub(super) struct Product {
    cells: Vec<Base>,
    shape: Shape,
    slots: Vec<Source>,
}

// No unverified input coordinates enter the summary. Keep the observed
// leaves only until the syntax walk has certified their origins.
enum Candidate {
    Scalar(Base),
    Product {
        shape: Shape,
        leaves: Vec<Data>,
        trace: bool,
    },
}

impl Candidate {
    fn inspect(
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
        let shape = match Shape::input(d, value, &mut leaves, &mut budget) {
            Some(shape) => shape,
            None if budget == 0 && annotation.is_none() => {
                leaves.clear();
                let mut remaining = rows::TREE_LIMIT;
                let shape = Shape::wide(
                    d,
                    value,
                    &mut leaves,
                    &mut FxHashMap::default(),
                    MAX_SHAPE,
                    &mut remaining,
                )?;
                // MixedProduct.compose indexes a tree of coordinates. A
                // shared tuple number is not an additional scalar leaf.
                if !shape.scalars() {
                    return None;
                }
                shape
            }
            None => return None,
        };
        if annotation.is_some_and(|ty| !shape.exact(d, ty)) {
            return None;
        }
        let mut trace = false;
        let mut computed = false;
        for leaf in &leaves {
            match leaf {
                Data::Scalar(_, Expr::Read(i)) if private(*i) => computed = true,
                Data::Scalar(_, Expr::Read(i)) if *i <= start.cell => trace = true,
                Data::Scalar(_, Expr::Literal(_)) => trace = true,
                _ => return None,
            }
        }
        computed.then_some(Self::Product {
            shape,
            leaves,
            trace,
        })
    }

    fn certify(self, args: &[Data], start: Position, origin: Origin) -> Option<Output> {
        match self {
            Self::Scalar(base) => Some(Output::Scalar(base)),
            Self::Product {
                shape,
                leaves,
                trace,
            } => {
                let mut inputs = Vec::new();
                if trace {
                    origin.flatten(&shape, &mut inputs);
                }
                let mut cells = Vec::new();
                let mut slots = Vec::with_capacity(leaves.len());
                let mut index = FxHashMap::default();
                for (position, leaf) in leaves.iter().enumerate() {
                    if let Data::Scalar(base, Expr::Read(slot)) = leaf
                        && *slot > start.cell
                    {
                        // Only the distinct private reads need fresh slots.
                        let id = *index.entry(*slot).or_insert_with(|| {
                            cells.push(*base);
                            cells.len() - 1
                        });
                        if cells[id] != *base {
                            return None;
                        }
                        slots.push(Source::Cell(id));
                    } else {
                        let input = inputs[position]?;
                        if !same_leaf(args.get(input)?, leaf) {
                            return None;
                        }
                        slots.push(Source::Input(input));
                    }
                }
                Some(Output::Product(Box::new(Product {
                    cells,
                    shape,
                    slots,
                })))
            }
        }
    }
}

impl Product {
    fn read(&self, input: &[Data], cells: &[Data]) -> Data {
        self.shape
            .assemble(&mut self.slots.iter().map(|source| match *source {
                Source::Input(i) => input[i].clone(),
                Source::Cell(i) => cells[i].clone(),
            }))
    }
}

impl Output {
    pub(super) fn witness(&self, d: &mut Driver<'_>, input: &[Data]) -> Data {
        let mut fresh = |b| d.store(b, Expr::Literal(Driver::filler(b)));
        match self {
            Self::Scalar(base) => fresh(*base),
            Self::Product(product) => {
                let cells: Vec<_> = product.cells.iter().copied().map(fresh).collect();
                product.read(input, &cells)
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
        let candidate = Candidate::inspect(d, result, f.result.as_ref(), start, end)?;

        let mut code = Private {
            args: &self.leaves,
            start,
            end,
            position: start,
            primitives: smallvec::SmallVec::new(),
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
            position: f.position,
            primitives: code.primitives.iter(),
            parameters: &self.parameters,
            inputs: matches!(candidate, Candidate::Product { trace: true, .. })
                .then(|| Origin::inputs(&self.shape)),
            locals: Vec::new(),
            children: children.iter(),
            remaining: MAX_TRACE,
        };
        let origin = syntax.expr(d, &f.body)?;
        if syntax.children.next().is_some() || syntax.primitives.next().is_some() {
            return None;
        }
        let output = candidate.certify(&self.leaves, start, origin)?;
        Some(Rc::new(Summary {
            inferred: f.inferred.get().is_some(),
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
            Self::List(_) | Self::Empty | Self::Shared(_) => false,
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
    primitives: smallvec::SmallVec<[Primitive; 2]>,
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
                // Primitive inputs are zero-based slots. Its contiguous
                // outputs have private typed initializers and no Eval.
                Step::Primitive(call) if call.result == self.position.cell => {
                    let op = call.op;
                    let (args, outputs) = op.signature();
                    if op.list_result()
                        || op.source_arity() != args.len()
                        || args
                            .iter()
                            .enumerate()
                            .any(|(i, _)| op.list_input(i) || !self.read(call.args[i] + 1))
                    {
                        return None;
                    }
                    for _ in outputs {
                        if !matches!(d.publish.get(self.position.cell), Some(Event::Private))
                            || !matches!(cells.next()?, Expr::Literal(_))
                        {
                            return None;
                        }
                        self.position.cell += 1;
                    }
                    self.primitives.push(op);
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
    position: Option<usize>,
    primitives: std::slice::Iter<'a, Primitive>,
    parameters: &'a [Formal],
    inputs: Option<Origin>,
    locals: Vec<(String, Origin)>,
    children: std::slice::Iter<'a, Child>,
    remaining: usize,
}

impl Syntax<'_> {
    fn expr(&mut self, d: &Driver<'_>, n: &Node) -> Option<Origin> {
        self.remaining = self.remaining.checked_sub(1)?;
        match n.kind() {
            K::OperatorChain => match &*d.chains.get(n)? {
                expression::Chain::Group(g) => self.group(d, g),
                expression::Chain::Application { nodes, primitive } => {
                    if let Some(op) = primitive.get().and_then(|p| p.at(self.position)) {
                        // BodyRequirements.compose. The resolver saved
                        // the entire application. Validate each child
                        // before matching its parent's actual transfer.
                        if nodes.len() != op.source_arity() + 2 {
                            return None;
                        }
                        for i in 2..nodes.len() {
                            self.expr(d, &nodes.at(i).single().ok()?)?;
                        }
                        return (*self.primitives.next()? == op).then_some(Origin::Unknown);
                    }
                    self.application(d, View::Saved(nodes))
                }
            },
            K::IntegerLiteral | K::FloatLiteral => Some(Origin::Unknown),
            K::StringLiteral if d.fixed_string(n) => Some(Origin::Unknown),
            K::IdentifierExpression => {
                let name = plain_identifier(n)?;
                if let Some((_, value)) = self.locals.iter().rev().find(|(s, _)| s == name) {
                    return Some(value.clone());
                }
                let index = self.parameters.iter().position(|p| p.name == name)?;
                Some(
                    self.inputs
                        .as_ref()
                        .map_or(Origin::Unknown, |v| v.field(index)),
                )
            }
            K::ParenthesizedExpression if product::comma(n) => {
                let mut fields = Vec::new();
                for child in n.children() {
                    let field = self.expr(d, &child)?;
                    if self.inputs.is_some() {
                        fields.push(field);
                    }
                }
                Some(if self.inputs.is_some() {
                    Origin::Tuple(fields.into())
                } else {
                    Origin::Unknown
                })
            }
            K::ParenthesizedExpression => self.expr(d, &single(n).ok()?),
            K::IndentedStatementBlock => self.block(d, n),
            K::BracedStatementBlockExpression if !product::record_literal(n) => self.block(d, n),
            K::IfExpression => {
                let (test, left, right) =
                    super::super::super::super::branch::condition::split_if(n).ok()?;
                self.expr(d, &test)?;
                self.expr(d, &left)?;
                self.expr(d, &right)?;
                Some(Origin::Unknown)
            }
            _ => None,
        }
    }

    // Only immutable, unannotated value bindings in the order actually
    // checked by Driver::sequence. Never skip a definition or a marker.
    fn block(&mut self, d: &Driver<'_>, n: &Node) -> Option<Origin> {
        let outer = self.locals.len();
        let mut statements = n
            .children()
            .filter(|s| s.kind() != K::BlockStatementSeparator)
            .peekable();
        while let Some(stmt) = statements.next() {
            self.remaining = self.remaining.checked_sub(1)?;
            match d.statements.get(&stmt)? {
                bindings::LocalStep::Value(_, bindings::ValuePattern::Bind(name), rhs) => {
                    if matches!(name.as_str(), "_" | "true" | "false") {
                        return None;
                    }
                    let value = self.expr(d, rhs)?;
                    self.locals.push((name.to_string(), value));
                }
                bindings::LocalStep::Expr(last) if statements.peek().is_none() => {
                    let value = self.expr(d, last)?;
                    self.locals.truncate(outer);
                    return Some(value);
                }
                _ => return None,
            }
        }
        None
    }

    fn group(&mut self, d: &Driver<'_>, group: &SavedGroup) -> Option<Origin> {
        self.remaining = self.remaining.checked_sub(1)?;
        match group {
            Tree::Operand(nodes) => self.application(d, View::Plain(nodes)),
            Tree::Binary(op, left, right) if op.method().is_some() => {
                self.group(d, left)?;
                self.group(d, right)?;
                Some(Origin::Unknown)
            }
            _ => None,
        }
    }

    fn application(&mut self, d: &Driver<'_>, view: View<'_>) -> Option<Origin> {
        let nodes = view.nodes();
        let (head, tail) = nodes.split_first()?;
        // Numeric selectors from a tuple have no method dispatch. The
        // producer was checked at this shape, including every argument.
        let mut args = tail;
        while let [rest @ .., field] = args {
            if field.kind() != K::FieldTail {
                break;
            }
            self.remaining = self.remaining.checked_sub(1)?;
            args = rest;
        }
        let mut value = if let Some(last) = args.last() {
            self.call(d, view, args, last)?
        } else {
            self.expr(d, head)?
        };
        for field in &tail[args.len()..] {
            value = value.field(product::index(field)?);
        }
        Some(value)
    }

    fn call(
        &mut self,
        d: &Driver<'_>,
        view: View<'_>,
        args: &[Node],
        last: &Node,
    ) -> Option<Origin> {
        plain_identifier(view.nodes().first()?)?;
        let mut arity = 0;
        let mut origins = Vec::new();
        for (i, node) in args.iter().enumerate() {
            match node.kind() {
                K::MlArgument => {
                    let value = self.expr(d, &view.at(i + 1).single().ok()?)?;
                    if self.inputs.is_some() {
                        origins.push(value);
                    }
                    arity += 1;
                }
                K::CallTail => {
                    let supplied = view.at(i + 1).arguments().ok()?;
                    if supplied.named_end != 0 || supplied.items.is_empty() {
                        return None;
                    }
                    arity += supplied.items.len();
                    for (_, arg) in &supplied.items {
                        let value = self.expr(d, arg)?;
                        if self.inputs.is_some() {
                            origins.push(value);
                        }
                    }
                }
                _ => return None,
            }
        }
        let child = self.children.next()?;
        let Shape::Tuple(params) = child.summary.input.as_ref() else {
            return None;
        };
        if child.site != *last || params.len() != arity {
            return None;
        }
        Some(if self.inputs.is_some() {
            Origin::call(origins, &child.summary)
        } else {
            Origin::Unknown
        })
    }
}

#[test]
fn mixed_product_coordinates_survive_changing_aliases_and_literal_payloads() {
    let read = |i| Data::Scalar(Base::Int, Expr::Read(i));
    let literal = |n: i32| Data::literal(Value::Num(n.into()));
    let tag = Shape::Read(Base::Int);
    let shape = Shape::Tuple(vec![
        tag.clone(),
        tag.clone(),
        Shape::Literal(Base::Int),
        tag.clone(),
        tag,
    ]);
    let candidate = Candidate::Product {
        shape,
        leaves: vec![read(1), read(3), literal(2), read(1), read(3)],
        trace: true,
    };
    let args = [read(1), read(1), literal(2)];
    let sources = Origin::Tuple(Rc::from([
        Origin::Input(1),
        Origin::Unknown,
        Origin::Input(2),
        Origin::Input(0),
        Origin::Unknown,
    ]));
    let Some(Output::Product(p)) = candidate.certify(&args, Position { cell: 2, pc: 0 }, sources)
    else {
        panic!("the two equal arguments have different origins");
    };
    assert_eq!(p.cells.len(), 1);
    let input = [read(7), read(11), literal(19)];
    let Data::Tuple(leaves) = p.read(&input, &[read(23)]) else {
        unreachable!();
    };
    let expected = [read(11), read(23), literal(19), read(7), read(23)];
    assert_eq!(leaves.len(), expected.len());
    assert!(leaves.iter().zip(&expected).all(|(a, b)| same_leaf(a, b)));
}
