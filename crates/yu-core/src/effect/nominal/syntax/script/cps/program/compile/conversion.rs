//! Numeric representation follows a fixed annotation. A candidate type
//! for an unchosen conditional or a default is not a demand.
use super::*;

pub(super) fn shape(facts: &Facts, ty: &Node) -> Option<Shape> {
    if ty
        .children()
        .any(|n| matches!(n.kind(), K::TypeArrowTail | K::BracketRow))
    {
        return None;
    }
    domain(facts, ty)
}

pub(super) fn domain(facts: &Facts, ty: &Node) -> Option<Shape> {
    let mut parts = ty.children().filter(|n| n.kind() != K::TypeArrowTail);
    if let Some(child) = parts.next() {
        if parts.next().is_some() {
            return None;
        }
        return match child.kind() {
            K::TypeApplyArgument if matches!(plain_identifier(ty), Some("array" | "list")) => {
                Some(Shape::List(Arc::new(shape(
                    facts,
                    &one(&child, K::TypeExpression).ok()?,
                )?)))
            }
            K::TypeApplyArgument if matches!(plain_identifier(ty), Some("vec" | "mat")) => {
                let Shape::Number(t) = shape(facts, &one(&child, K::TypeExpression).ok()?)? else {
                    return None;
                };
                Some(Shape::Dense(t))
            }
            K::ParenthesizedTypeGroup => {
                let fields = child
                    .children()
                    .map(|f| shape(facts, &f))
                    .collect::<Vec<_>>();
                if fields.len() == 1 && !tokens(&child).any(|t| t.kind() == K::Comma) {
                    fields.into_iter().next()?
                } else {
                    fields
                        .iter()
                        .any(Option::is_some)
                        .then(|| Shape::Tuple(fields.into()))
                }
            }
            _ => None,
        };
    }
    facts
        .aliases
        .primitive_at(ty, plain_identifier(ty)?)
        .filter(|t| matches!(t, Base::Rat | Base::Float))
        .map(Shape::Number)
}

impl Compiler<'_> {
    pub(super) fn cast(&mut self, x: Src, ty: Option<Shape>) -> Src {
        let Some(shape) = ty else { return x };
        if matches!(x, Src::Global(_)) && matches!(shape, Shape::List(_)) {
            self.views.demand(x, &shape, &self.p.code);
            return x;
        }
        let id = self.p.conversions.len() as u32;
        self.p.conversions.push(shape);
        self.produce(self.top, Instr::Cast(self.top, x, id))
    }
}

#[derive(Default)]
pub(super) struct Views {
    aliases: Vec<(u32, u32)>,
    demands: Vec<(u32, Shape)>,
}

impl Views {
    pub(super) fn alias(&mut self, x: u32, y: u32) {
        self.aliases.push((x, y));
    }

    pub(super) fn demand(&mut self, x: Src, shape: &Shape, code: &[Instr]) {
        let slot = match x {
            Src::Global(i) => i,
            Src::Local(i)
                if let Some(&Instr::Load(j, Src::Global(r))) = code.last()
                    && i == j =>
            {
                r
            }
            _ => return,
        };
        self.demands.push((slot, shape.clone()));
    }

    // Invariant list elements agree at all aliases of one binding.
    // Resolve connected components just once before any output.
    pub(super) fn solve(self, p: &mut Program) {
        if self.demands.is_empty() {
            return;
        }
        let mut links = vec![Vec::new(); p.globals];
        for (x, y) in self.aliases {
            links[x as usize].push(y);
            links[y as usize].push(x);
        }
        p.initial.resize(p.globals, None);
        let mut todo = Vec::new();
        for (slot, target) in self.demands {
            todo.push(slot);
            while let Some(i) = todo.pop() {
                let tag = &mut p.initial[i as usize];
                if tag.is_none() {
                    *tag = Some(target.clone());
                    todo.extend(&links[i as usize]);
                }
            }
        }
    }
}
