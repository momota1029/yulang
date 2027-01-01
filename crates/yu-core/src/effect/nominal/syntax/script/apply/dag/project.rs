//! Compose projections from calls observed in evaluation order.
use super::*;
use circuit::{Builder, Slot};

type Coordinates = smallvec::SmallVec<[Slot; 2]>;

pub(super) struct Trace<'a> {
    parameters: &'a [Formal],
    args: Vec<Slot>,
    pub(super) builder: Builder,
    pub(super) kinds: Vec<&'a Shape>,
    remaining: usize,
    pub(super) calls: std::vec::IntoIter<Child>,
    pub(super) nested: usize,
}

impl<'a> Trace<'a> {
    pub(super) fn new(
        parameters: &'a [Formal],
        shape: &'a Shape,
        children: Vec<Child>,
    ) -> Option<Self> {
        let Shape::Tuple(formals) = shape else {
            return None;
        };
        let mut trace = Self {
            parameters,
            args: Vec::with_capacity(formals.len()),
            builder: Builder::default(),
            kinds: Vec::new(),
            remaining: MAX_TRACE,
            calls: children.into_iter(),
            nested: 0,
        };
        let mut tuples = Coordinates::new();
        for shape in formals {
            let value = trace.input(shape, &mut tuples)?;
            trace.args.push(value);
        }
        Some(trace)
    }

    // Allocate coordinates by position even if two values were equal.
    fn input(&mut self, shape: &'a Shape, tuples: &mut Coordinates) -> Option<Slot> {
        match shape {
            Shape::Shared(i) => tuples.get(*i).copied(),
            Shape::Tuple(fields) => {
                let items = fields
                    .iter()
                    .map(|f| self.input(f, tuples))
                    .collect::<Option<_>>()?;
                let slot = self.builder.tuple(items);
                tuples.push(slot);
                Some(slot)
            }
            _ => {
                let index = self.kinds.len();
                self.kinds.push(shape);
                Some(Slot::Input(index))
            }
        }
    }

    // Rebuild a child's coordinate substitution. A shared input must
    // be the very same symbolic value, not merely have the right shape.
    fn bind(
        &self,
        shape: &Shape,
        actual: Slot,
        tuples: &mut Coordinates,
        slots: &mut Coordinates,
    ) -> Option<()> {
        match shape {
            Shape::Shared(i) => (*tuples.get(*i)? == actual).then_some(())?,
            Shape::Tuple(fields) => {
                let args = self.builder.fields(actual)?;
                if fields.len() != args.len() {
                    return None;
                }
                for (field, &part) in fields.iter().zip(args) {
                    self.bind(field, part, tuples, slots)?;
                }
                tuples.push(actual);
            }
            _ => {
                let Slot::Input(i) = actual else { return None };
                if self.kinds[i] != shape {
                    return None;
                }
                slots.push(actual);
            }
        }
        Some(())
    }

    // Use the operand group selected by normal resolution. Each call
    // must have returned its own summary at precisely this argument site.
    pub(super) fn project(&mut self, d: &Driver<'_>, expr: &Node) -> Option<Slot> {
        self.remaining = self.remaining.checked_sub(1)?;
        match expr.kind() {
            K::IdentifierExpression => {
                let name = plain_identifier(expr)?;
                let index = self.parameters.iter().position(|p| p.name == name)?;
                self.args.get(index).copied()
            }
            K::ParenthesizedExpression if product::comma(expr) => {
                let fields = expr
                    .children()
                    .map(|child| self.project(d, &child))
                    .collect::<Option<_>>()?;
                Some(self.builder.tuple(fields))
            }
            K::ParenthesizedExpression | K::MlArgument => self.project(d, &single(expr).ok()?),
            K::OperatorChain => {
                let chain = d.chains.get(expr)?;
                let expression::Chain::Application { nodes, .. } = &*chain else {
                    return None;
                };
                let (head, tail) = nodes.split_first()?;
                let (mut value, fields) = match tail {
                    [arg, ..]
                        if head.kind() == K::IdentifierExpression
                            && matches!(arg.kind(), K::MlArgument | K::CallTail) =>
                    {
                        let mut rest = tail;
                        let mut last = arg;
                        let mut args = Vec::new();
                        while let [a, after @ ..] = rest {
                            match a.kind() {
                                K::MlArgument => args.push(self.project(
                                    d,
                                    &nodes.at(nodes.len() - rest.len()).single().ok()?,
                                )?),
                                K::CallTail => {
                                    let supplied =
                                        nodes.at(nodes.len() - rest.len()).arguments().ok()?;
                                    if supplied.named_end != 0 || supplied.items.is_empty() {
                                        return None;
                                    }
                                    for (_, arg) in &supplied.items {
                                        args.push(self.project(d, arg)?);
                                    }
                                }
                                _ => break,
                            }
                            last = a;
                            rest = after;
                        }
                        let Child {
                            site,
                            summary: called,
                            ..
                        } = self.calls.next()?;
                        let Output::Project(result) = &called.output else {
                            return None;
                        };
                        let Shape::Tuple(parameters) = called.input.as_ref() else {
                            return None;
                        };
                        if site != *last || args.len() != parameters.len() {
                            return None;
                        }
                        self.nested = self.nested.max(called.frames);
                        let mut tuples = Coordinates::new();
                        let mut slots = Coordinates::new();
                        for (shape, arg) in parameters.iter().zip(args) {
                            self.bind(shape, arg, &mut tuples, &mut slots)?;
                        }
                        (self.builder.call(result, &slots), rest)
                    }
                    _ => (self.project(d, head)?, tail),
                };
                for field in fields {
                    if field.kind() != K::FieldTail {
                        return None;
                    }
                    value = *self.builder.fields(value)?.get(product::index(field)?)?;
                }
                Some(value)
            }
            _ => None,
        }
    }
}
