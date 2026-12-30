//! Compose projections from calls observed in evaluation order.
use super::*;

impl Projection {
    fn select(shape: &Shape, i: usize) -> Option<Self> {
        let Shape::Tuple(fields) = shape else {
            return None;
        };
        let field = fields.get(i)?;
        let first = fields[..i].iter().map(Shape::width).sum::<usize>();
        Some(Self {
            shape: field.clone(),
            slots: (first..first + field.width()).collect(),
        })
    }

    fn field(self, i: usize) -> Option<Self> {
        let Shape::Tuple(fields) = self.shape else {
            return None;
        };
        let field = fields.get(i)?;
        let first = fields[..i].iter().map(Shape::width).sum::<usize>();
        Some(Self {
            shape: field.clone(),
            slots: self.slots.get(first..first + field.width())?.to_vec(),
        })
    }

    pub(super) fn read(&self, input: &[Data]) -> Data {
        self.shape
            .assemble(&mut self.slots.iter().map(|&i| input[i].clone()))
    }
}

pub(super) struct Trace<'a> {
    pub(super) parameters: &'a [Formal],
    pub(super) shape: &'a Shape,
    pub(super) remaining: usize,
    pub(super) calls: std::vec::IntoIter<Child>,
    pub(super) nested: usize,
}

impl Trace<'_> {
    // Use the operand group selected by normal resolution. Each call
    // must have returned its own summary at precisely this argument site.
    pub(super) fn project(&mut self, d: &Driver<'_>, expr: &Node) -> Option<Projection> {
        self.remaining = self.remaining.checked_sub(1)?;
        match expr.kind() {
            K::IdentifierExpression => {
                let name = plain_identifier(expr)?;
                let index = self.parameters.iter().position(|p| p.name == name)?;
                Projection::select(self.shape, index)
            }
            K::ParenthesizedExpression if product::comma(expr) => {
                let mut shape = Vec::new();
                let mut slots = Vec::new();
                for child in expr.children() {
                    let part = self.project(d, &child)?;
                    shape.push(part.shape);
                    slots.extend(part.slots);
                }
                Some(Projection {
                    shape: Shape::Tuple(shape),
                    slots,
                })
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
                                K::MlArgument => args.push(self.project(d, &single(a).ok()?)?),
                                K::CallTail => {
                                    let supplied = Arguments::read(a).ok()?;
                                    if supplied.named_end != 0 || supplied.items.is_empty() {
                                        return None;
                                    }
                                    for (_, arg) in supplied.items {
                                        args.push(self.project(d, &arg)?);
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
                        if site != *last || !args.iter().map(|p| &p.shape).eq(parameters) {
                            return None;
                        }
                        self.nested = self.nested.max(called.frames);
                        let parts: Vec<_> = args.into_iter().flat_map(|p| p.slots).collect();
                        let slots = result.slots.iter().map(|&i| parts[i]).collect();
                        (
                            Projection {
                                shape: result.shape.clone(),
                                slots,
                            },
                            rest,
                        )
                    }
                    _ => (self.project(d, head)?, tail),
                };
                for field in fields {
                    if field.kind() != K::FieldTail {
                        return None;
                    }
                    value = value.field(product::index(field)?)?;
                }
                Some(value)
            }
            _ => None,
        }
    }
}
