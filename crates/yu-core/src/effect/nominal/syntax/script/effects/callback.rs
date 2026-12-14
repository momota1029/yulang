//! §5.4–5.5. The permissions on the path of a callback apply only
//! to new delimiters. Its original callers keep their own visibility.
use super::*;

type Mask = Rc<Permission>;

// Fresh.ScriptPermission.dispatch. Passing a protected callback to
// a glob parameter cannot make a previously hidden request visible.
fn meet(a: &Mask, b: &Mask) -> Mask {
    use Permission::*;
    match (a.as_ref(), b.as_ref()) {
        (Glob, _) | (_, Hidden) => b.clone(),
        (_, Glob) | (Hidden, _) => a.clone(),
        (Only(_), Only(_)) => Rc::new(a.intersect(b)),
    }
}

// Handler owners are instruction offsets. A condition label is from
// a separate namespace and can have the same numeric value.
#[derive(Copy, Clone, Eq, PartialEq)]
enum Delimiter {
    Handler(usize),
    Condition(usize, u64),
}

#[derive(Default, Clone)]
pub(in super::super) struct Visibility(Vec<(Delimiter, Mask)>);

impl Visibility {
    pub(super) fn push(&mut self, owner: usize) {
        self.0
            .push((Delimiter::Handler(owner), Rc::new(Permission::Glob)));
    }

    pub(super) fn pop(&mut self, owner: usize) {
        let frame = self.0.pop();
        debug_assert!(frame.is_some_and(|(id, _)| id == Delimiter::Handler(owner)));
    }

    pub(super) fn admits(&self, owner: usize, parent: u64) -> bool {
        self.0
            .iter()
            .any(|(id, mask)| *id == Delimiter::Handler(owner) && mask.allows(parent))
    }

    pub(in super::super) fn enter_condition(&mut self, label: usize, parent: u64) {
        self.0.push((
            Delimiter::Condition(label, parent),
            Rc::new(Permission::Glob),
        ));
    }

    pub(in super::super) fn leave_condition(&mut self, label: usize) {
        let frame = self.0.pop();
        debug_assert!(matches!(frame, Some((Delimiter::Condition(id, _), _)) if id == label));
    }

    pub(in super::super) fn conditions(&self) -> impl DoubleEndedIterator<Item = usize> + '_ {
        self.0.iter().filter_map(|(id, mask)| match id {
            Delimiter::Condition(label, parent) if mask.allows(*parent) => Some(*label),
            _ => None,
        })
    }

    pub(super) fn expose(&mut self, caller: &Self, mask: &Mask) {
        if matches!(mask.as_ref(), Permission::Hidden) {
            return;
        }
        for (owner, m) in &caller.0 {
            if !self.0.iter().any(|(id, _)| id == owner) {
                self.0.push((*owner, meet(m, mask)));
            }
        }
    }
}

#[derive(Clone)]
pub(in super::super) struct Callback {
    pub(in super::super) callee: Data,
    origin: Visibility,
    mask: Mask,
    checks: Vec<(Option<Ty>, Option<Ty>)>,
}

impl Data {
    fn target_slot(&self) -> Option<usize> {
        match self {
            Self::Restricted(_, f) => f.target_slot(),
            Self::Callback(c) => c.callee.target_slot(),
            Self::Closure(slot) => Some(*slot),
            _ => None,
        }
    }

    // Replace only the dispatch slot. The lexical visibility, input
    // checks and weak positions still belong to the enclosing callback.
    pub(in super::super) fn selected_target(&self, target: Data) -> Data {
        match self {
            Self::Restricted(k, f) => Self::Restricted(*k, Rc::new(f.selected_target(target))),
            Self::Callback(c) => {
                let mut next = (**c).clone();
                next.callee = c.callee.selected_target(target);
                Self::Callback(Rc::new(next))
            }
            Self::Closure(_) => target,
            _ => unreachable!("target_slot only descends through callable wrappers"),
        }
    }

    pub(in super::super) fn callable(&self) -> bool {
        matches!(
            self,
            Self::Function(_)
                | Self::Partial(_)
                | Self::Fold(_)
                | Self::Closure(_)
                | Self::Resume(_)
                | Self::Lambda(..)
                | Self::Restricted(..)
                | Self::Callback(_)
        )
    }

    fn protect_fields(&mut self, caller: &Env) {
        match self {
            Self::Record(_, fields) => {
                for item in Rc::make_mut(fields).values_mut() {
                    item.protect_fields(caller);
                }
            }
            Self::Tuple(items) | Self::List(items) => {
                for item in Rc::make_mut(items) {
                    item.protect_fields(caller);
                }
            }
            Self::Symbol(_, Some(arg)) => Rc::make_mut(arg).protect_fields(caller),
            Self::Optional(pair) => Rc::make_mut(pair).1.protect_fields(caller),
            Self::Variant(_, origin) => {
                origin.get_or_insert_with(|| Rc::new(caller.visible.clone()));
            }
            Self::Handler(spec, bound) if spec.parameters.unary() && spec.queue.is_none() => {
                Bound::protect_arms(bound, caller, Rc::new(Permission::Hidden));
            }
            v if v.callable() => {
                let cb = Callback::cross(caller, v.clone(), Rc::new(Permission::Hidden));
                *v = Data::Callback(Rc::new(cb));
            }
            _ => (),
        }
    }
}

impl Bound {
    // A handler used as a callback still evaluates its argument inside
    // its delimiter. The callback mask applies to its arms separately.
    fn protect_arms(bound: &mut Option<Rc<Self>>, env: &Env, mask: Mask) {
        let b = Rc::make_mut(bound.get_or_insert_with(Rc::default));
        if let Some((origin, prior)) = &mut b.arms {
            origin.expose(&env.visible, prior);
            *prior = meet(prior, &mask);
        } else {
            b.arms = Some((env.visible.clone(), mask));
        }
    }
}

impl Callback {
    pub(super) fn unit_thunk(&self) -> bool {
        matches!(self.checks.as_slice(), [(Some(Ty::Unit), None)])
    }

    // Forwarding through the same signature can repeat a check.
    // Both the entry scope and permissions for future handlers must agree.
    pub(super) fn interchangeable(&self, other: &Self, env: &Env, effects: &Effects) -> bool {
        let scope = |f: &Self| {
            let mut v = f.origin.clone();
            v.expose(&env.visible, &f.mask);
            v
        };
        self.checks.first().map_or_else(
            || other.checks.is_empty(),
            |ty| {
                !other.checks.is_empty()
                    && self
                        .checks
                        .iter()
                        .chain(&other.checks)
                        .all(|other| other == ty)
            },
        ) && effects
            .catalog
            .ops
            .iter()
            .all(|s| self.mask.allows(s.mark.parent) == other.mask.allows(s.mark.parent))
            && effects.same_visibility(&scope(self), &scope(other))
    }

    fn cross(caller: &Env, arg: Data, mask: Mask) -> Self {
        if let Data::Callback(f) = arg {
            let mut f = Rc::unwrap_or_clone(f);
            f.origin.expose(&caller.visible, &f.mask);
            f.mask = meet(&f.mask, &mask);
            return f;
        }
        Self {
            callee: arg.protected(caller),
            origin: caller.visible.clone(),
            mask,
            checks: Vec::new(),
        }
    }
}

struct Signature {
    input: Option<Ty>,
    output: Option<Ty>,
    permission: Permission,
    row: Option<Node>,
}

impl Driver<'_> {
    // Normally evaluate strict arguments once before dispatch. Select
    // first if an alternative binds a computation or inserts a record.
    // A nested closure's slot is relative until the outer one is opened.
    pub(in super::super) fn before_arguments(&self, f: &Data, c_style: bool) -> Option<usize> {
        let slot = f.target_slot()?;
        let root = self.effects.origin(slot);
        if self.effects.families.contains(&root) {
            return None; // recursive thunk calls have a unit argument
        }
        self.effects
            .closures
            .get(&root)?
            .iter()
            .any(|v| v.body.target_slot().is_some() || v.body.needs_syntax(c_style))
            .then_some(slot)
    }

    // The payload is unpacked only after the VM knows its producing
    // site. Crossing another boundary must preserve the first origin.
    pub(in super::super) fn dispatch_variant(
        &mut self,
        slot: usize,
        origin: Option<Rc<Visibility>>,
        site: &Node,
        mut apply: impl FnMut(&mut Self, Data) -> Check<Data>,
    ) -> Check<Data> {
        let caller = origin.map(|v| Env {
            visible: Rc::unwrap_or_clone(v),
            ..Env::default()
        });
        self.dispatch(slot, site, |d, mut v| {
            if let Some(env) = &caller {
                v.protect_fields(env);
            }
            apply(d, v)
        })
    }

    pub(in super::super) fn hidden_callback(&self, env: &Env, mut arg: Data) -> Data {
        if !self.effects.catalog.ops.is_empty() {
            arg.protect_fields(env);
        }
        arg
    }

    pub(in super::super) fn parameter(
        &mut self,
        env: &mut Env,
        pat: &Node,
        arg: Data,
        site: &Node,
    ) -> Check<()> {
        if let Ok([id, ann]) = children(pat, [K::IdentifierPattern, K::PatternTypeAnnotation])
            && let Ok(ty) = one(&ann, K::TypeExpression)
        {
            if rows::annotation(&ty).is_some() {
                let value = self.bind_computation(&ann, arg, site)?;
                let name = identifier(&id)?;
                if name != "_" {
                    env.insert(name, value);
                }
                return Ok(());
            }
            if let Some(arrow) = ty.last_child().filter(|n| n.kind() == K::TypeArrowTail) {
                let Signature {
                    input,
                    output,
                    permission,
                    ..
                } = self.callback_signature(&ty, arrow)?;
                let value = match arg {
                    Data::Handler(spec, mut bound)
                        if spec.parameters.unary()
                            && spec.queue.is_none()
                            && input.is_none()
                            && output.is_none() =>
                    {
                        Bound::protect_arms(&mut bound, env, Rc::new(permission));
                        Data::Handler(spec, bound)
                    }
                    arg if arg.callable() => {
                        let mut f = Callback::cross(env, arg, Rc::new(permission));
                        f.checks.push((input, output));
                        Data::Callback(Rc::new(f))
                    }
                    _ => return Err(mismatch(site)),
                };
                let name = identifier(&id)?;
                if name != "_" {
                    env.insert(name, value);
                }
                return Ok(());
            }
        }
        let arg = self.hidden_callback(env, arg);
        self.bind(env, pat, arg, site)
    }

    fn callback_signature(&self, ty: &Node, arrow: Node) -> Check<Signature> {
        let mut parts = ty.children().peekable();
        let input_arg = parts.next_if(Ty::argument);
        if parts.next().as_ref() != Some(&arrow)
            || parts.next().is_some()
            || !tokens(&arrow).map(|t| t.kind()).eq([K::Arrow])
        {
            return Err(unsupported(ty));
        }
        let input = self.callback_type(ty, input_arg)?;
        let result = one(&arrow, K::TypeExpression)?;
        let mut parts = result.children().peekable();
        let row = parts.next_if(|c| c.kind() == K::BracketRow);
        let permission = match &row {
            Some(r) => self.effects.catalog.permission(r)?,
            None => Permission::Hidden,
        };
        let output_arg = parts.next_if(Ty::argument);
        if parts.next().is_some() {
            return Err(unsupported(&result));
        }
        let output = self.callback_type(&result, output_arg)?;
        Ok(Signature {
            input,
            output,
            permission,
            row,
        })
    }

    pub(in super::super) fn open_callback(&self, ty: &Node, arrow: Node) -> Check<rows::Callback> {
        let sig = self.callback_signature(ty, arrow)?;
        let bound = |v: Option<Ty>| {
            v.map(|t| t.bound().ok_or_else(|| unsupported(ty)))
                .transpose()
        };
        Ok(rows::Callback {
            input: bound(sig.input)?,
            output: bound(sig.output)?,
            grant: Self::grant(sig.permission, sig.row)?,
        })
    }

    pub(in super::super) fn computation_grant(&self, row: Node) -> Check<rows::Grant> {
        let catalog = &self.effects.catalog;
        let mut grant = Self::grant(catalog.permission(&row)?, Some(row))?;
        if let Permission::Only(ids) = &grant.permission {
            let mut keys: Vec<_> = ids.iter().flat_map(|&p| catalog.keys(p)).collect();
            keys.sort_unstable();
            keys.dedup();
            grant.keys = keys.into_boxed_slice();
        }
        Ok(grant)
    }

    fn grant(permission: Permission, row: Option<Node>) -> Check<rows::Grant> {
        let mut names = Vec::new();
        if let Some(row) = row {
            for item in row.children() {
                if item.first_child().is_some() {
                    return Err(unsupported(&item));
                }
                names.push(identifier(&item)?);
            }
            names.sort();
            names.dedup();
        }
        Ok(rows::Grant {
            permission,
            names,
            keys: Box::default(),
        })
    }

    fn callback_type(&self, ty: &Node, arg: Option<Node>) -> Check<Option<Ty>> {
        if arg.is_none() && identifier(ty)? == "_" {
            return Ok(None);
        }
        Ty::read(&self.types, ty, arg).map(Some)
    }

    pub(in super::super) fn callback(
        &mut self,
        env: &Env,
        f: &Callback,
        mut arg: Data,
        site: &Node,
    ) -> Check<Data> {
        for (input, _) in f.checks.iter().rev() {
            if let Some(ty) = input {
                arg = self.typed_port(arg, *ty, site)?.data(Some(*ty));
            }
        }
        let mut caller = Env::default();
        caller.inherit(env);
        caller.visible = f.origin.clone();
        caller.visible.expose(&env.visible, &f.mask);
        let mut result = self.supply(&caller, f.callee.clone(), arg, site)?;
        for (_, output) in &f.checks {
            if let Some(ty) = output {
                result = self.typed_port(result, *ty, site)?.data(Some(*ty));
            }
        }
        Ok(result)
    }
}
