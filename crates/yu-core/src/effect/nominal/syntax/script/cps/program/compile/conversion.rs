//! Numeric representation follows a fixed annotation. A candidate type
//! for an unchosen conditional or a default is not a demand.
use super::*;
use crate::effect::nominal::syntax::script::{lists, symbols};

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
    fn sequence_scope(&self) -> lists::SequenceScope<'_> {
        lists::SequenceScope {
            lib: self.lib,
            link: self.annotation_link,
            bundled: self.bundled,
            types: &self.facts.types,
            shapes: &self.facts.shapes,
        }
    }

    pub(super) fn argument_domain(&mut self, ty: &Node, depth: usize) -> Check<Option<Shape>> {
        if depth >= 96 {
            return Err(unsupported(ty));
        }
        if let Some(shape) = self.facts.mixed_numbers.get(ty) {
            return Ok(Some(shape.clone()));
        }
        let mut parts = ty
            .children()
            .filter(|n| !matches!(n.kind(), K::TypeArrowTail | K::BracketRow));
        let Some(group) = parts.next() else {
            let row = ty.first_child().is_some_and(|x| x.kind() == K::BracketRow);
            if let Some(record) = self.facts.types.aliases.record(ty, row) {
                return self.record_view(&record, depth);
            }
            return Ok(plain_identifier(ty)
                .and_then(|name| {
                    if ty.children().any(|n| n.kind() == K::TypeArrowTail) {
                        self.facts
                            .types
                            .aliases
                            .scalar_endpoint_at(ty, name)
                            .ok()
                            .flatten()
                            .and_then(Base::from_name)
                    } else {
                        self.facts.types.aliases.primitive_at(ty, name)
                    }
                })
                .filter(|t| matches!(t, Base::Rat | Base::Float))
                .map(Shape::Number));
        };
        if group.kind() == K::TypePathTail
            && let Some(arg) = self.sequence_scope().argument(ty, false)
        {
            let item = self.argument_shape(&one(&arg, K::TypeExpression)?, depth + 1)?;
            return Ok(item.map(|shape| Shape::List(Arc::new(shape))));
        }
        if group.kind() == K::TypeApplyArgument {
            let Some(name) = plain_identifier(ty) else {
                return Ok(None);
            };
            let mut args = Vec::new();
            for arg in std::iter::once(group).chain(parts) {
                if arg.kind() != K::TypeApplyArgument {
                    return Ok(None);
                }
                args.push(self.argument_shape(&one(&arg, K::TypeExpression)?, depth + 1)?);
            }
            if name == "ref"
                && !self.facts.reference_args.is_empty()
                && !self.facts.shapes.contains_key(name)
                && let [_, Some(center)] = args.as_slice()
            {
                let update = self.callback_view(Some(center.clone()), Some(center.clone()))?;
                return Ok(self
                    .callback_view(update, None)?
                    .map(|run| Shape::Reference(Arc::new(run))));
            }
            return Ok(self.applied(name, args));
        }
        if parts.next().is_some() {
            return Ok(None);
        }
        if group.kind() == K::PolymorphicVariantType {
            let mut shapes = Vec::new();
            for tag in group.children() {
                if let Some(payload) = symbols::payload(&tag)?
                    && let Some(shape) = self.argument_shape(&payload, depth + 1)?
                {
                    shapes.push((format!(":{}", identifier(&tag)?).into(), shape));
                }
            }
            return Ok((!shapes.is_empty()).then(|| Shape::Variant(shapes.into())));
        }
        if group.kind() == K::NamedRecordType {
            return self.record_view(&group, depth);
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
        self.callback_view(input, output)
    }

    pub(super) fn callback_view(
        &mut self,
        input: Option<Shape>,
        output: Option<Shape>,
    ) -> Check<Option<Shape>> {
        if input.is_none() && output.is_none() {
            return Ok(None);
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

    // A list passes the same parameter contract to each element.
    // Resolve the path to each annotated callback through products and
    // tags. Nominal data already have their own layout grants.
    pub(super) fn parameter_grants(&mut self, ty: &Node) -> Check<PayloadGrants> {
        self.payload_grants(ty, 0)
    }

    fn payload_grants(&mut self, ty: &Node, depth: usize) -> Check<PayloadGrants> {
        let Some(parameter) = symbols::Parameter::read(self.sequence_scope(), ty) else {
            return Ok(Box::default());
        };
        if depth >= 96 {
            return Err(unsupported(ty));
        }
        let mut grants = Vec::new();
        let root = parameter.root();
        for (index, field) in root.children().enumerate() {
            let (key, payload) = match root.kind() {
                K::PolymorphicVariantType => {
                    let Some(payload) = symbols::payload(&field)? else {
                        continue;
                    };
                    let tag = GrantKey::Tag(format!(":{}", identifier(&field)?).into());
                    if let Some(grant) = self.field_grant(Some(&payload))? {
                        grants.push((tag, grant));
                        continue;
                    }
                    (tag, payload)
                }
                K::NamedRecordType if field.kind() == K::NamedRecordTypeClose => break,
                K::NamedRecordType => {
                    let (name, _) =
                        crate::effect::nominal::syntax::script::product::field_name(&field)?;
                    (
                        GrantKey::Field(name.into()),
                        one(&field, K::TypeExpression)?,
                    )
                }
                K::ParenthesizedTypeGroup => (GrantKey::Index(index), field),
                _ => return Err(unsupported(root)),
            };
            let inner = self.payload_grants(&payload, depth + 1)?;
            if !inner.is_empty() {
                let index = self.permission(&[]);
                self.p.tag_permissions.insert(index, inner);
                grants.push((key, index));
            }
        }
        Ok(grants.into_boxed_slice())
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

impl Compiler<'_> {
    fn record_view(&mut self, group: &Node, depth: usize) -> Check<Option<Shape>> {
        use crate::effect::nominal::syntax::script::product::field_name;
        let mut fields = Vec::new();
        for field in group.children() {
            if field.kind() == K::NamedRecordTypeClose {
                break;
            }
            if field.kind() != K::TypeRecordField {
                return Err(unsupported(&field));
            }
            let (name, optional) = field_name(&field)?;
            let ty = one(&field, K::TypeExpression)?;
            fields.push(Field {
                name: name.into(),
                optional,
                shape: self.argument_shape(&ty, depth + 1)?,
            });
        }
        // The annotation can also narrow the set of visible keys.
        Ok(Some(Shape::Record(fields.into())))
    }

    fn applied(&self, name: &str, args: Vec<Option<Shape>>) -> Option<Shape> {
        if args.iter().all(Option::is_none) {
            return None;
        }
        if let Some(shape) = self.facts.shapes.get(name) {
            let fields = shape
                .ordered
                .iter()
                .map(|(key, ty)| {
                    if ty.is_some() {
                        return None;
                    }
                    args.get(shape.parameter_index(key).ok()?)?.clone()
                })
                .collect::<Vec<_>>();
            return fields
                .iter()
                .any(Option::is_some)
                .then(|| Shape::Structure(fields.into()));
        }
        let mut tags = Vec::new();
        let mut add = |label: &str, index: usize| {
            if let Some(Some(shape)) = args.get(index) {
                tags.push((Arc::from(format!("{name}::{label}")), shape.clone()));
            }
        };
        match (name, args.as_slice()) {
            ("array" | "list", [Some(item)]) => return Some(Shape::List(Arc::new(item.clone()))),
            ("vec" | "mat", [Some(Shape::Number(t))]) => return Some(Shape::Dense(*t)),
            ("result", [_, _]) if !self.variants.contains_key(name) => {
                add("ok", 0);
                add("err", 1);
            }
            ("opt", [_]) if !self.variants.contains_key(name) => add("just", 0),
            _ => {
                let scope = &self.facts.types;
                for (label, column) in scope.result_layout(scope.owner(name)?).variants {
                    if let Some(i) = column.checked_sub(1) {
                        add(&label, i);
                    }
                }
            }
        }
        (!tags.is_empty()).then(|| Shape::Variant(tags.into()))
    }
}
