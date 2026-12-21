//! Numeric representation follows a fixed annotation. A candidate type
//! for an unchosen conditional or a default is not a demand.
use super::*;

impl Compiler<'_> {
    pub(super) fn cast(&mut self, x: Src, ty: Option<Shape>) -> Src {
        let Some(shape) = ty else { return x };
        if matches!(x, Src::Global(_)) && matches!(shape, Shape::List(_)) {
            self.views.demand(x, &shape, &self.p.code);
            return x;
        }
        let id = self.conversion(shape);
        self.produce(self.top, Instr::Cast(self.top, x, id))
    }

    pub(super) fn conversion(&mut self, shape: Shape) -> u32 {
        let id = self.p.conversions.len() as u32;
        self.p.conversions.push(shape);
        id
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

// An operation or a stored field can have a function type anywhere in
// its product shape. Strict callback views reuse the ordinary closure
// and return machinery. They introduce no handler or permission.
impl Compiler<'_> {
    pub(super) fn argument_domain(&mut self, ty: &Node, depth: usize) -> Check<Option<Shape>> {
        if depth >= 96 {
            return Err(unsupported(ty));
        }
        let mut parts = ty
            .children()
            .filter(|n| !matches!(n.kind(), K::TypeArrowTail | K::BracketRow));
        let Some(group) = parts.next() else {
            return Ok(plain_identifier(ty)
                .and_then(|name| self.facts.aliases.primitive_at(ty, name))
                .filter(|t| matches!(t, Base::Rat | Base::Float))
                .map(Shape::Number));
        };
        if parts.next().is_some() {
            return Ok(None);
        }
        if group.kind() == K::TypeApplyArgument {
            let arg = one(&group, K::TypeExpression)?;
            return Ok(match plain_identifier(ty) {
                Some("array" | "list") => self
                    .argument_shape(&arg, depth + 1)?
                    .map(|s| Shape::List(Arc::new(s))),
                Some("vec" | "mat") => match self.argument_shape(&arg, depth + 1)? {
                    Some(Shape::Number(t)) => Some(Shape::Dense(t)),
                    _ => None,
                },
                _ => None,
            });
        }
        if group.kind() != K::ParenthesizedTypeGroup {
            return Ok(None);
        }
        let mut fields = group
            .children()
            .map(|f| self.argument_shape(&f, depth + 1))
            .collect::<Check<Vec<_>>>()?;
        if fields.len() == 1 && !tokens(&group).any(|t| t.kind() == K::Comma) {
            return Ok(fields.pop().flatten());
        }
        Ok(fields
            .iter()
            .any(Option::is_some)
            .then(|| Shape::Tuple(fields.into())))
    }

    pub(super) fn argument_shape(&mut self, ty: &Node, depth: usize) -> Check<Option<Shape>> {
        let input = self.argument_domain(ty, depth)?;
        let Some(arrow) = ty.children().find(|n| n.kind() == K::TypeArrowTail) else {
            return Ok(input);
        };
        let output = self.argument_shape(&one(&arrow, K::TypeExpression)?, depth + 1)?;
        if input.is_none() && output.is_none() {
            return Ok(None);
        }
        if !tokens(&arrow).map(|t| t.kind()).eq([K::Arrow])
            || ty.first_child().is_some_and(|t| t.kind() == K::BracketRow)
        {
            return Err(unsupported(ty));
        }
        let params = [bindings::Param::transparent()];
        let id = self.reserve(&params);
        self.function_code(id, &params, None, output, 0, |c| {
            let dst = c.top;
            let x = c.cast(Src::Local(1), input);
            // A callback view has exactly one free variable, installed
            // by V::widen when the original function becomes available.
            Ok(c.call(dst, Src::Up(0), &[x]))
        })?;
        Ok(Some(Shape::Callback(id)))
    }

    // Read the row of the field's own codomain. A callback passed
    // *to* that field can have a completely different permission.
    pub(super) fn field_grant(&mut self, ty: Option<&Node>) -> Check<Option<usize>> {
        let Some(mut ty) = ty.cloned() else {
            return Ok(None);
        };
        while let Ok(group) = one(&ty, K::ParenthesizedTypeGroup)
            && !tokens(&group).any(|t| t.kind() == K::Comma)
            && let Ok(inner) = one(&group, K::TypeExpression)
        {
            ty = inner
        }
        let Some(row) = ty
            .children()
            .find(|n| n.kind() == K::TypeArrowTail)
            .and_then(|n| n.first_child())
            .and_then(|n| n.first_child())
            .filter(|n| n.kind() == K::BracketRow)
        else {
            return Ok(None);
        };
        let names = bindings::visible(&row)?;
        Ok(Some(self.permission(&names)))
    }
}
