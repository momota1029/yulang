//! Share pure projections and fixed product checks within one driver.
//! PureCallDAG.dispatch_exact and ScalarCheckDAG.share_exact.
//! Ordinary application still resolves the callee and binds the arguments.
use super::*;
use rustc_hash::FxHashMap;

mod circuit;
mod project;
use circuit::Projection;
mod scalar;

// Keep flat scalar certification bounded. Pure projections can also
// read larger products using explicit references to shared subtuples.
const MAX_SHAPE: usize = 64;
const MAX_TRACE: usize = 128;

#[derive(Default)]
pub(in super::super) struct Calls {
    // Retain the definition, not just its address. Two modules can share
    // a green tree and a source offset, but have different callees.
    parameters: FxHashMap<*const Definition, Parameters>,
    ready: FxHashMap<(*const Definition, Rc<Shape>), Rc<Summary>>,
    recording: Option<Vec<Child>>,
    check_only: bool,
}

#[cfg(test)]
mod tests;

impl Calls {
    pub(in super::super) fn for_check(check: bool) -> Option<Box<Self>> {
        #[cfg(test)]
        let enabled = check || tests::EXECUTE.get();
        #[cfg(not(test))]
        let enabled = check;
        enabled.then(|| {
            Box::new(Self {
                check_only: check,
                ..Self::default()
            })
        })
    }
}

// A parent validates only its own private steps. Each completed child
// vouches for the interval it just emitted, including all descendants.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Position {
    cell: usize,
    pc: usize,
}

impl Position {
    fn here(d: &Driver<'_>) -> Self {
        Self {
            cell: d.cells.len(),
            pc: d.steps.len(),
        }
    }
}

struct Child {
    site: Node,
    summary: Rc<Summary>,
    start: Position,
    end: Position,
}

impl Driver<'_> {
    fn record_child(
        parent: &mut Option<Vec<Child>>,
        site: &Node,
        child: &Rc<Summary>,
        start: Position,
        end: Position,
    ) {
        if let Some(chain) = parent {
            if chain.len() == MAX_TRACE {
                *parent = None;
            } else {
                chain.push(Child {
                    site: site.clone(),
                    summary: child.clone(),
                    start,
                    end,
                });
            }
        }
    }

    pub(super) fn check_call(
        &mut self,
        f: &Rc<Definition>,
        local: Env,
        bound: BoundAt,
        site: &Node,
    ) -> Check<Data> {
        let Some(input) = Input::bind(self, f, &local) else {
            self.calls.as_mut().unwrap().recording = None;
            return self.expand_call(f, local, bound, site);
        };
        // A receiver or a captured binding belongs to this invocation.
        // Its caller did not record those extra arguments.
        if input.isolated {
            self.calls.as_mut().unwrap().recording = None;
        }
        let start = Position::here(self);
        let key = (Rc::as_ptr(f), input.shape.clone());
        let table = self.calls.as_mut().unwrap();
        if let Some(saved) = table.ready.get(&key)
            && saved.inferred == f.inferred.get().is_some()
            && saved.numeric == local.numeric
            && self.depth + saved.frames <= bindings::CALL_LIMIT
        {
            let saved = saved.clone();
            let value = match &saved.output {
                Output::Project(p) => p.read(&input.leaves),
                Output::Scalar(_) | Output::Product(_) => {
                    #[cfg(test)]
                    tests::SCALARS.update(|k| k + 1);
                    // MixedProduct.replay. Rebind external leaves at this call.
                    // No runnable script is built from a check-only driver.
                    saved.output.witness(self, &input.leaves)
                }
            };
            let end = Position::here(self);
            Self::record_child(
                &mut self.calls.as_mut().unwrap().recording,
                site,
                &saved,
                start,
                end,
            );
            #[cfg(test)]
            tests::HITS.update(|k| k + 1);
            return Ok(value);
        }
        // Invalidate a parent when any child cannot be certified. A
        // deeper call takes the ordinary path to preserve the error site.
        #[cfg(test)]
        tests::EXPANSIONS.update(|k| k + 1);
        let parent = table.recording.take();
        table.recording = Some(Vec::new());
        let state = |d: &Self| (d.effects.pending(), d.weak.ties.len());
        let numeric = local.numeric.clone();
        let before = state(self);
        let mut value = self.expand_call(f, local, bound, site);
        let children = self.calls.as_mut().unwrap().recording.take();
        let end = Position::here(self);
        let saved = match (children, &mut value) {
            (Some(children), Ok(v)) if before == state(self) => {
                if start == end && numeric.is_none() {
                    input.close(self, f, children, v)
                } else if self.calls.as_ref().unwrap().check_only {
                    input.scalar(self, f, &children, v, start, end, numeric)
                } else {
                    None
                }
            }
            _ => None,
        };
        let table = self.calls.as_mut().unwrap();
        if let Some(saved) = saved {
            table.recording = parent;
            Self::record_child(&mut table.recording, site, &saved, start, end);
            table.ready.insert(key, saved);
        }
        value
    }
}

struct Summary {
    inferred: bool,
    wide: bool,
    _owner: Rc<Definition>,
    input: Rc<Shape>,
    numeric: Option<Rc<rows::arithmetic::Selection>>,
    output: Output,
    frames: usize,
}

// A slot in a summary denotes a coordinate of *this* argument. Never
// save a Data, a register number, or a value from a previous call.
#[derive(Clone, Eq, PartialEq, Hash)]
enum Shape {
    // The scalar compiler can introduce input slots for reads even
    // when a literal in the same position needs no transfer.
    Read(Base),
    Literal(Base),
    List(Option<Base>),
    Empty,
    Tuple(Vec<Shape>),
    // The wide signature numbers complete tuples in postorder.
    Shared(usize),
}

enum Output {
    Project(Projection),
    Scalar(Base),
    Product(Box<scalar::Product>),
}

impl Shape {
    fn input(
        d: &Driver<'_>,
        value: &Data,
        leaves: &mut Vec<Data>,
        budget: &mut usize,
    ) -> Option<Self> {
        *budget = budget.checked_sub(1)?;
        if let Data::Tuple(fields) = value {
            return fields
                .iter()
                .map(|v| Self::input(d, v, leaves, budget))
                .collect::<Option<_>>()
                .map(Self::Tuple);
        }
        let leaf = Self::atom(d, value)?;
        leaves.push(value.clone());
        Some(leaf)
    }

    fn atom(d: &Driver<'_>, value: &Data) -> Option<Self> {
        Some(match value {
            // A polymorphic [] can instantiate columns at a use site.
            Data::Sequence(i) if d.general_empty(*i) => Self::Empty,
            Data::Sequence(i) => Self::List(d.fixed_list(*i)),
            Data::Scalar(b, Expr::Read(_)) => Self::Read(*b),
            Data::Scalar(b, Expr::Literal(_)) => Self::Literal(*b),
            _ => return None,
        })
    }

    // Keep the actuals alive while recording pointer identities.
    // Only prior tuple numbers become part of the key.
    fn wide(
        d: &Driver<'_>,
        value: &Data,
        leaves: &mut Vec<Data>,
        tuples: &mut FxHashMap<*const [Data], usize>,
        depth: usize,
        remaining: &mut usize,
    ) -> Option<Self> {
        *remaining = remaining.checked_sub(1)?;
        let Data::Tuple(fields) = value else {
            let leaf = Self::atom(d, value)?;
            leaves.push(value.clone());
            return Some(leaf);
        };
        let key = Rc::as_ptr(fields);
        if let Some(&i) = tuples.get(&key) {
            return Some(Self::Shared(i));
        }
        let next = depth.checked_sub(1)?;
        if fields.len() > *remaining {
            return None;
        }
        let fields = fields
            .iter()
            .map(|v| Self::wide(d, v, leaves, tuples, next, remaining))
            .collect::<Option<_>>()?;
        tuples.insert(key, tuples.len());
        Some(Self::Tuple(fields))
    }

    fn width(&self) -> usize {
        match self {
            Self::Tuple(fields) => fields.iter().map(Self::width).sum(),
            _ => 1,
        }
    }

    fn assemble(&self, leaves: &mut impl Iterator<Item = Data>) -> Data {
        match self {
            Self::Tuple(fields) => Data::Tuple(fields.iter().map(|t| t.assemble(leaves)).collect()),
            _ => leaves.next().expect("one input coordinate per leaf"),
        }
    }

    // An array ascription can constrain another occurrence even without
    // emitting a step. Accept only exact, already fixed list centers and
    // scalar annotations that cannot widen the representation.
    fn exact(&self, d: &Driver<'_>, ty: &Node) -> bool {
        if let Some(inner) = product::transparent_type_group(ty, false) {
            return self.exact(d, &inner);
        }
        match self {
            Self::List(Some(base)) => {
                identifier_text(ty).as_deref() == Ok("list")
                    && d.is_list_annotation(ty)
                    && d.annotation_scalar_element(ty).ok() == Some(*base)
            }
            Self::List(None) | Self::Empty | Self::Shared(_) => false,
            Self::Read(base) | Self::Literal(base) => bare_scalar(ty) == Some(*base),
            Self::Tuple(fields) => single(ty).is_ok_and(|group| {
                group.kind() == K::ParenthesizedTypeGroup
                    && group.children().count() == fields.len()
                    && fields
                        .iter()
                        .zip(group.children())
                        .all(|(v, t)| v.exact(d, &t))
            }),
        }
    }
}

fn same_leaf(x: &Data, y: &Data) -> bool {
    match (x, y) {
        (Data::Sequence(i), Data::Sequence(j)) => i == j,
        (Data::Scalar(a, Expr::Read(i)), Data::Scalar(b, Expr::Read(j))) => a == b && i == j,
        (Data::Scalar(a, Expr::Literal(i)), Data::Scalar(b, Expr::Literal(j))) => a == b && i == j,
        _ => false,
    }
}

// Eligibility of a parameter pattern depends only on its declaration.
// Keep this owner alive even if no call ever produces a summary.
struct Parameters {
    _owner: Rc<Definition>,
    plan: Option<Rc<[Formal]>>,
}

struct Formal {
    name: String,
    annotation: Annotation,
}

enum Annotation {
    None,
    Scalar(Base),
    Other(Node),
}

impl Parameters {
    fn read(f: &Rc<Definition>, local: &Env, isolated: bool) -> Self {
        #[cfg(test)]
        tests::PREPARATIONS.update(|k| k + 1);
        Self {
            _owner: f.clone(),
            plan: if isolated {
                Self::scope(f, local)
            } else {
                f.params.iter().map(Formal::read).collect()
            },
        }
    }

    // Keep the names, never the cells or the order of a hash table.
    // Later applications must supply all names and the same cardinality.
    fn scope(f: &Definition, local: &Env) -> Option<Rc<[Formal]>> {
        let mut names = f
            .params
            .iter()
            .map(Formal::read)
            .collect::<Option<Vec<_>>>()?;
        for name in local.names.keys() {
            if !names.iter().any(|p| p.name == name) {
                names.push(Formal {
                    name: name.to_owned(),
                    annotation: Annotation::None,
                });
            }
        }
        (names.len() == local.names.len()).then(|| names.into())
    }
}

impl Formal {
    fn read(p: &Param) -> Option<Self> {
        let Param::Pattern {
            node,
            effective,
            optional_record: false,
            computation: false,
            ..
        } = p
        else {
            return None;
        };
        let parameter = effective.open(node)?;
        if parameter.head.kind() != K::IdentifierPattern || !parameter.aliases.is_empty() {
            return None;
        }
        let name = identifier(&parameter.head).ok()?;
        if matches!(name.as_str(), "true" | "false") {
            return None;
        }
        // Only a bare scalar can be read independently of list resolution
        // and the argument's shape. Keep all other sites for Shape::exact.
        let annotation = match parameter.annotation {
            None => Annotation::None,
            Some(ty) => match bare_scalar(&ty) {
                Some(base) => Annotation::Scalar(base),
                None => Annotation::Other(ty),
            },
        };
        Some(Self { name, annotation })
    }
}

fn bare_scalar(ty: &Node) -> Option<Base> {
    if ty.first_child().is_some() {
        return None;
    }
    Base::from_name(&identifier_text(ty).ok()?)
}

struct Input {
    isolated: bool,
    wide: bool,
    parameters: Rc<[Formal]>,
    shape: Rc<Shape>,
    leaves: Vec<Data>,
}

impl Input {
    fn bind(d: &mut Driver<'_>, f: &Rc<Definition>, local: &Env) -> Option<Self> {
        let isolated = !f.module_binding || f.receiver.is_some();
        if !(f.body.kind() == K::OperatorChain
            || (d.calls.as_ref()?.check_only
                && matches!(
                    f.body.kind(),
                    K::IndentedStatementBlock | K::BracedStatementBlockExpression
                )))
            || f.recursive.get()
            || f.local_loop.is_some()
            || f.erased().is_some()
            || !f.clauses.is_empty()
            || !d.casts.is_empty()
            || d.cps.is_some()
            || d.effects.in_box
            || local.names.is_empty()
            || local.names.len() > MAX_SHAPE
            || f.params.len() > MAX_SHAPE
            || local.role_slots.is_some()
            || (local.numeric.is_some() && !d.calls.as_ref()?.check_only)
            || local.representations.is_some()
            || local.peers.is_some()
            || local.slot_stamp.is_some()
            || local.marker.is_some()
            || local.result_choices.is_some()
        {
            return None;
        }
        if isolated {
            if !d.calls.as_ref()?.check_only
                || f.lifted.get().is_some()
                || f.inferred.get().is_some_and(|s| {
                    !s.pure_call(f.params.len() + usize::from(f.receiver.is_some()))
                })
                || local.position != f.position
                || !local
                    .names
                    .values()
                    .all(|v| matches!(v, Data::Scalar(_, Expr::Read(_) | Expr::Literal(_))))
            {
                return None;
            }
        } else if local.names.len() != f.params.len()
            || !f.inferred.get()?.pure_call(f.params.len())
        {
            return None;
        }
        let parameters = d
            .calls
            .as_mut()?
            .parameters
            .entry(Rc::as_ptr(f))
            .or_insert_with(|| Parameters::read(f, local, isolated))
            .plan
            .clone()?;
        if parameters.len() != local.names.len() {
            return None;
        }
        // Ordinary calls keep the small signature without a tuple table.
        // At the flat limit restart on a graph of the current arguments.
        let mut budget = MAX_SHAPE;
        let mut leaves = Vec::new();
        let mut params = Vec::with_capacity(parameters.len());
        for p in parameters.iter() {
            let Some(shape) = Shape::input(d, local.get(&p.name)?, &mut leaves, &mut budget) else {
                if budget != 0
                    || f.body.kind() != K::OperatorChain
                    || local.numeric.is_some()
                    || f.result.is_some()
                    || !parameters
                        .iter()
                        .all(|p| matches!(p.annotation, Annotation::None))
                {
                    return None;
                }
                let mut tuples = FxHashMap::default();
                let mut remaining = rows::TREE_LIMIT;
                leaves.clear();
                let shapes = parameters
                    .iter()
                    .map(|p| {
                        Shape::wide(
                            d,
                            local.get(&p.name)?,
                            &mut leaves,
                            &mut tuples,
                            MAX_SHAPE,
                            &mut remaining,
                        )
                    })
                    .collect::<Option<_>>()?;
                return Some(Self {
                    isolated,
                    parameters,
                    shape: Rc::new(Shape::Tuple(shapes)),
                    leaves,
                    wide: true,
                });
            };
            match (&p.annotation, &shape) {
                (Annotation::None, _) => (),
                (Annotation::Scalar(base), Shape::Read(b) | Shape::Literal(b)) if b == base => (),
                (Annotation::Other(ty), _) if shape.exact(d, ty) => (),
                _ => return None,
            }
            params.push(shape);
        }
        Some(Self {
            isolated,
            parameters,
            shape: Rc::new(Shape::Tuple(params)),
            wide: false,
            leaves,
        })
    }

    fn close(
        self,
        d: &Driver<'_>,
        f: &Rc<Definition>,
        children: Vec<Child>,
        result: &mut Data,
    ) -> Option<Rc<Summary>> {
        // An explicit annotation still needs the bounded, exact shape
        // check. Never infer a conversion by looking at the first value.
        if let Some(ty) = &f.result {
            let mut budget = MAX_SHAPE;
            let shape = Shape::input(d, result, &mut Vec::new(), &mut budget)?;
            if !shape.exact(d, ty) {
                return None;
            }
        }
        let mut trace = project::Trace::new(&self.parameters, &self.shape, children)?;
        let root = trace.project(d, &f.body)?;
        if trace.calls.next().is_some() {
            return None;
        }
        let output = trace.builder.finish(root);
        output.verify(d, &self.leaves, result, &trace.kinds)?;
        let frames = trace.nested + 1;
        Some(Rc::new(Summary {
            inferred: f.inferred.get().is_some(),
            wide: self.wide,
            _owner: f.clone(),
            input: self.shape,
            numeric: None,
            output: Output::Project(output),
            frames,
        }))
    }
}
