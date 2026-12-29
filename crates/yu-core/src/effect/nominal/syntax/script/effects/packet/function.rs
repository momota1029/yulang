//! §5.1, §5.5. Function payloads keep their captured environment and
//! latent row until the arm actually calls them.
use super::super::super::super::acts;
use super::super::catalog::{Parameter, ParameterKind};
use super::*;

// A declaration stores symbolic names. Concrete graph ports belong to
// the send or arm that opens the packet, never to the declaration.
pub(in super::super::super) enum MemberType {
    Fixed(Fixed),
    Local(String),
    Arrow(Box<Self>, Latent, Box<Self>),
}

pub(in super::super::super) enum Latent {
    Pure,
    Glob,
    Named(String),
    Parameter(usize),
}

pub(in super::super::super) struct Fixed(Ty);

impl Fixed {
    pub(in super::super::super) fn payload(&self) -> Option<rows::Payload> {
        self.0.payload()
    }
}

impl MemberType {
    fn fixed(&self) -> Option<Ty> {
        match self {
            Self::Fixed(t) => Some(t.0),
            _ => None,
        }
    }

    fn read(
        node: &Node,
        types: &declarations::Scope,
        params: &mut HashMap<String, Parameter>,
    ) -> Check<Self> {
        let mut parts = node.children().peekable();
        // The preceding arrow consumes the result's leading row.
        parts.next_if(|n| n.kind() == K::BracketRow);
        let arg = parts.next_if(Ty::argument);
        let input = if arg.is_none()
            && let Ok(name) = acts::variable(node)
        {
            // Parent values need a family payload port. Never open them
            // as operation-local variables inside a packet.
            if params.contains_key(&name) {
                return Err(unsupported(node));
            }
            Self::Local(name)
        } else {
            let ty = Ty::read(types, node, arg)?;
            Self::Fixed(Fixed(ty))
        };
        let Some(arrow) = parts.next() else {
            return Ok(input);
        };
        if arrow.kind() != K::TypeArrowTail
            || parts.next().is_some()
            || !tokens(&arrow).map(|t| t.kind()).eq([K::Arrow])
        {
            return Err(unsupported(node));
        }
        let result = one(&arrow, K::TypeExpression)?;
        let latent = if let Some(row) = result.first_child().filter(|n| n.kind() == K::BracketRow)
            && row.first_child().is_some()
        {
            let item = one(&row, K::TypeExpression)?;
            if item.first_child().is_some() {
                return Err(unsupported(&item));
            }
            if let Ok(name) = acts::variable(&item) {
                match params.get_mut(&name) {
                    Some(param) => Latent::Parameter(param.slot(ParameterKind::Row, &item)?),
                    None => Latent::Named(name),
                }
            } else if identifier(&item)? == "_" {
                Latent::Glob
            } else {
                return Err(unsupported(&item));
            }
        } else {
            Latent::Pure
        };
        Ok(Self::Arrow(
            Box::new(input),
            latent,
            Box::new(Self::read(&result, types, params)?),
        ))
    }
}

impl Payload {
    // Establish visibility at the sender, before the handler opens the
    // saved packet. A named row shares effects, not capture permission.
    pub(in super::super) fn cross(
        &self,
        env: &Env,
        mut arg: Data,
        module: casts::Module,
        next: &mut usize,
    ) -> Data {
        match (self, &mut arg) {
            (Self::Member(ty), value) if value.callable() => {
                if let MemberType::Arrow(input, latent, output) = ty.as_ref() {
                    let grant = match latent {
                        Latent::Glob => Permission::Glob,
                        _ => Permission::Hidden,
                    };
                    return Callback::packet(
                        env,
                        arg,
                        grant,
                        next,
                        (input.fixed(), output.fixed()),
                        module,
                    );
                }
            }
            (Self::Tuple(cols), Data::Tuple(xs)) if self.has_callback() => {
                for (col, item) in cols.iter().zip(Rc::make_mut(xs)) {
                    if let Some(nested) = col.nested() {
                        *item = nested.cross(env, item.clone(), module, next);
                    }
                }
            }
            _ => {}
        }
        arg
    }

    pub(in super::super) fn has_callback(&self) -> bool {
        match self {
            Self::Member(ty) => matches!(ty.as_ref(), MemberType::Arrow(..)),
            Self::Tuple(cols) => cols
                .iter()
                .any(|c| c.nested().is_some_and(Self::has_callback)),
            _ => false,
        }
    }

    // Only an operation opens local quantifiers. Ordinary record
    // annotations and error constructors keep their own type rules.
    pub(in super::super) fn operation(
        group: &Node,
        types: &declarations::Scope,
        params: &mut HashMap<String, Parameter>,
    ) -> Check<Self> {
        let callback = |n: &Node| {
            n.last_child()
                .is_some_and(|tail| tail.kind() == K::TypeArrowTail)
        };
        if group.kind() != K::ParenthesizedTypeGroup || !group.children().any(|n| callback(&n)) {
            return Self::product(group, types);
        }
        // A comma describes a tuple even when the group has one child.
        let single = group.children().nth(1).is_none() && !product::comma(group);
        let mut fields = Vec::new();
        for node in group.children() {
            if node.kind() != K::TypeExpression {
                return Err(unsupported(&node));
            }
            if callback(&node) || acts::variable(&node).is_ok() {
                if node
                    .first_child()
                    .is_some_and(|n| n.kind() == K::BracketRow)
                {
                    return Err(unsupported(&node));
                }
                let ty = Self::Member(Rc::new(MemberType::read(&node, types, params)?));
                if single {
                    return Ok(ty);
                }
                fields.push(Column {
                    node,
                    ty: ColumnType::Nested(Rc::new(ty)),
                    optional: false,
                });
            } else {
                fields.push(Column::read(node, false, types, ProductContext::Packet)?);
            }
        }
        Ok(Self::Tuple(fields.into()))
    }
}
