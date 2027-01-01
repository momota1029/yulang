//! §5.4–5.5. The permissions on the path of a callback apply only
//! to new delimiters. Its original callers keep their own visibility.
use super::super::super::aliases::{after_path, has_path};
use super::*;
use crate::recursive::branch::handlers::visibility;
#[cfg(test)]
pub(super) mod certificate;
mod routing;
pub(super) use routing::Transfers;

type Mask = Rc<Permission>;

// A data-position row names the operations visible through the field.
// A tail contributes to the nominal argument, never to the grant.
pub(in super::super) struct FieldRow {
    pub named: Vec<(String, u64, Vec<usize>)>,
    pub tail: Option<usize>,
    pub local: Option<String>,
}

impl Catalog {
    pub(in super::super) fn field_row(
        &self,
        row: &Node,
        shape: &attached::Shape,
    ) -> Check<FieldRow> {
        use super::super::super::acts::variable;
        let mut named = Vec::new();
        let mut tail = None;
        let mut local = None;
        let index = |key: String, node: &Node| {
            shape
                .slot(&key)
                .ok_or_else(|| error(node, Cause::Unknown(key)))
        };
        for item in row.children() {
            if let Ok(key) = variable(&item) {
                if let Some(slot) = shape.slot(&key) {
                    if tail.replace(slot).is_some() {
                        return Err(unsupported(&item));
                    }
                } else if local.replace(key).is_some() {
                    return Err(unsupported(&item));
                }
                continue;
            }
            let (name, count) = Self::row_name(&item)?;
            let (parent, arity) = self
                .family(&name, &item)
                .ok_or_else(|| self.unknown_family(name.clone(), &item))?;
            if count != arity {
                return Err(unsupported(&item));
            }
            let args = item
                .children()
                .filter(|x| x.kind() == K::TypeApplyArgument)
                .map(|arg| index(variable(&one(&arg, K::TypeExpression)?)?, &arg))
                .collect::<Check<Vec<_>>>()?;
            if args.len() != arity {
                return Err(unsupported(&item));
            }
            named.push((name, parent, args));
        }
        Ok(FieldRow { named, tail, local })
    }
}

impl Effects {
    // The packet's slots are relative to its saved layout. Returning
    // through the tree cancels the same parameter suffix as a direct
    // field return, without loading or relocating the captures.
    fn release_tree(&mut self, slot: usize, leaving: &impl Fn(usize) -> bool) {
        if let Some(tree) = self.trees.get(&self.origin(slot)) {
            for root in tree.callbacks.values() {
                let arms = self
                    .closures
                    .get_mut(root)
                    .expect("declared tree callback slot");
                for arm in Rc::make_mut(arms) {
                    arm.body.release_callback(leaving);
                }
            }
        }
    }

    pub(super) fn accepts_callback(&self, to: usize, from: usize) -> bool {
        let (dest, src) = (self.origin(to), self.origin(from));
        if dest == src {
            return true;
        }
        let (Some(targets), Some(actual)) = (self.closures.get(&dest), self.closures.get(&src))
        else {
            return false;
        };
        // join_closures orders alternatives by their originating Pack.
        // A tag identifies both the code and the layout of its captures.
        actual
            .iter()
            .all(|v| v.other.is_empty() && targets.binary_search_by_key(&v.tag, |a| a.tag).is_ok())
    }
}

impl Driver<'_> {
    // Use the solved graph of forwarding edges, never a union over
    // unrelated parameters. Read every initial slot before changing
    // its dispatch table, including when the transfers form a cycle.
    pub(super) fn callback_layout(
        &mut self,
        local: &mut Env,
        routes: &[rows::CallbackRoute],
        site: &Node,
    ) -> Check<()> {
        if self.route_callbacks(local, routes, None, site)? {
            return Ok(());
        }
        let mut replacements = Vec::new();
        for route in routes {
            let name = &route.name;
            let Some(Data::Callback(target)) = local.get(name) else {
                continue;
            };
            let Data::Closure(slot) = target.callee else {
                continue;
            };
            let mut choices = vec![Port::Closure(slot)];
            for source in &route.sources {
                if let Some(Data::Callback(cb)) = local.get(source)
                    && let Data::Closure(from) = cb.callee
                    && target.interchangeable(cb, local, &self.effects)
                {
                    choices.push(Port::Closure(from));
                }
            }
            if choices.len() > 1 {
                let Port::Closure(to) = self.join_closures(&choices, site)? else {
                    return Err(mismatch(site));
                };
                self.steps.push(Step::Set { to, from: slot });
                replacements.push((name, to));
            }
        }
        for (name, to) in replacements {
            let Some(Data::Callback(cb)) = local.names.get_mut(name) else {
                return Err(unsupported(site));
            };
            Rc::make_mut(cb).callee = Data::Closure(to);
        }
        Ok(())
    }
}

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
    // The slot currently being dispatched. A recursive handler can have
    // many activations with the very same instruction address.
    Installation(usize, usize),
    Condition(usize, u64),
    Exit(usize, u64, u64),
}

type Frame = (Delimiter, Mask, Arc<[usize]>);

// A call inherits the installed delimiters and the producer's guards.
// Share each stack independently until an entry is added or changed.
#[derive(Clone)]
struct SharedStack<T>(Option<Rc<Vec<T>>>);

impl<T> Default for SharedStack<T> {
    fn default() -> Self {
        Self(None)
    }
}

impl<T: Clone> SharedStack<T> {
    fn edit(&mut self) -> &mut Vec<T> {
        Rc::make_mut(self.0.get_or_insert_with(Default::default))
    }
}

impl<T> std::ops::Deref for SharedStack<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        self.0.as_deref().map_or(&[], Vec::as_slice)
    }
}

impl<'a, T> IntoIterator for &'a SharedStack<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

// A packet holds the first crossing until the caller regains it.
// Its members are opened lazily under that caller's visibility.
pub(in super::super) struct PacketOrigin {
    at: usize,
    pub(super) visible: Visibility,
}

impl PacketOrigin {
    fn capture(caller: &Env, next: &mut usize) -> Rc<Self> {
        *next += 1;
        Rc::new(Self {
            at: *next,
            visible: caller.visible.clone(),
        })
    }

    fn release(origin: &mut Option<Rc<Self>>, leaving: &impl Fn(usize) -> bool) {
        if origin.as_ref().is_some_and(|v| leaving(v.at)) {
            *origin = None;
        }
    }
}

#[derive(Default, Clone)]
pub(in super::super) struct Visibility {
    // Each delimiter remembers which parameter boundaries surrounded
    // its installation. A closure can re-enter those boundaries later.
    frames: SharedStack<Frame>,
    scopes: Arc<[usize]>,
    // Parameters crossed by the producer of a request. These are
    // independent of the scopes surrounding a newly installed handler.
    guards: SharedStack<(usize, Mask)>,
    // A higher-order argument can cross back to the caller while the
    // callback producing it still cannot see the caller's new handlers.
    suspended: Option<Rc<Suspended>>,
}

struct Suspended {
    barrier: usize,
    // Record the permission before the static compiler discards it.
    #[cfg(test)]
    grant: Mask,
    outside: Visibility,
}

impl Visibility {
    pub(super) fn protection(&self, parent: u64) -> Arc<[usize]> {
        if self.guards.is_empty() {
            return Arc::default();
        }
        self.guards
            .iter()
            .filter_map(|(at, mask)| (!mask.allows(parent)).then_some(*at))
            .collect()
    }

    pub(super) fn guarded(&self, parameter: usize) -> bool {
        self.guards.iter().any(|(at, _)| *at == parameter)
    }

    pub(super) fn intervening(&self, handler: usize) -> Intervening {
        let scopes = self
            .frames
            .iter()
            .find_map(|(id, _, scopes)| {
                (*id == Delimiter::Handler(handler)).then(|| scopes.clone())
            })
            .unwrap_or_default();
        Intervening { handler, scopes }
    }

    pub(in super::super) fn enter_parameters(&mut self, before: usize, after: usize) {
        if before < after {
            self.scopes = self
                .scopes
                .iter()
                .copied()
                .chain(before + 1..=after)
                .collect();
        }
    }

    pub(in super::super) fn capture_scopes(&mut self, env: &Env) {
        self.scopes.clone_from(&env.visible.scopes);
    }

    // Re-enter the lexical part of a closure without moving a caller's
    // already installed handlers inside its captured parameter boundaries.
    pub(in super::super) fn enter(&mut self, caller: &Self) {
        let captured = self.scopes.clone();
        self.clone_from(caller);
        if captured.iter().any(|at| !caller.scopes.contains(at)) {
            self.scopes = caller
                .scopes
                .iter()
                .chain(captured.iter().filter(|at| !caller.scopes.contains(at)))
                .copied()
                .collect();
        }
    }

    // enter appends just the captured scopes absent at the call site.
    // Partial application and closures can re-enter a parameter older
    // than this invocation. On return undo exactly this suffix, including
    // any fresh parameters stacked on top, never a caller's own window.
    pub(in super::super) fn returning_to(
        &self,
        caller: &Self,
        before: usize,
    ) -> impl FnOnce(Data, &mut Effects) -> Data + use<> {
        let start = caller.scopes.len();
        let captured = (self.scopes.len() > start).then(|| self.scopes.clone());
        move |mut result, effects| {
            if let Some(scopes) = captured {
                result.release_while(effects, &|at| {
                    visibility::leave(at > before, || scopes[start..].contains(&at))
                });
            }
            result
        }
    }

    pub(super) fn installations(&self, parent: u64) -> Vec<(usize, usize, u64)> {
        self.frames
            .iter()
            .filter_map(|(id, mask, _)| match *id {
                Delimiter::Installation(owner, slot) if mask.allows(parent) => {
                    Some((owner, slot, parent))
                }
                _ => None,
            })
            .collect()
    }

    pub(super) fn push(&mut self, owner: usize) {
        self.frames.edit().push((
            Delimiter::Handler(owner),
            Rc::new(Permission::Glob),
            self.scopes.clone(),
        ));
    }

    // §5.4. The action of a declared handler crosses its parameter. Its
    // delimiter sees only the listed effects, and the arms can install
    // new ones around the resumed rest of the action.
    pub(super) fn cross_action(&mut self, owner: usize, at: usize, grant: &Rc<Permission>) {
        for (id, mask, _) in self.frames.edit() {
            if *id == Delimiter::Handler(owner) {
                *mask = meet(mask, grant);
            }
        }
        self.guards.edit().push((at, grant.clone()));
    }

    pub(super) fn pop(&mut self, owner: usize) {
        let frame = self.frames.edit().pop();
        debug_assert!(frame.is_some_and(|(id, _, _)| id == Delimiter::Handler(owner)));
    }

    pub(super) fn admits(&self, owner: usize, parent: u64) -> bool {
        self.frames
            .iter()
            .any(|(id, mask, _)| *id == Delimiter::Handler(owner) && mask.allows(parent))
    }

    // §3c.4, §5.4. An unlabelled return chooses the innermost
    // *visible* handler of this operation. An explicit label instead
    // carries its lexical jump target even across callback boundaries.
    pub(in super::super) fn enter_exit(&mut self, label: usize, mark: &Mark) {
        self.frames.edit().push((
            Delimiter::Exit(label, mark.parent, mark.op),
            Rc::new(Permission::Glob),
            self.scopes.clone(),
        ));
    }

    pub(super) fn exits(&self) -> impl DoubleEndedIterator<Item = (usize, u64, u64)> + '_ {
        self.frames.iter().filter_map(|(id, mask, _)| match *id {
            Delimiter::Exit(label, parent, op) if mask.allows(parent) => Some((label, parent, op)),
            _ => None,
        })
    }

    pub(in super::super) fn exit(&self, mark: &Mark) -> Option<usize> {
        self.exits()
            .rev()
            .find_map(|(id, parent, op)| (parent == mark.parent && op == mark.op).then_some(id))
    }

    pub(in super::super) fn enter_condition(&mut self, label: usize, parent: u64, glob: &Mask) {
        self.frames.edit().push((
            Delimiter::Condition(label, parent),
            glob.clone(),
            self.scopes.clone(),
        ));
    }

    pub(in super::super) fn leave_condition(&mut self, label: usize) {
        let frame = self.frames.edit().pop();
        debug_assert!(matches!(frame, Some((Delimiter::Condition(id, _), _, _)) if id == label));
    }

    pub(in super::super) fn conditions(&self) -> impl DoubleEndedIterator<Item = usize> + '_ {
        self.frames.iter().filter_map(|(id, mask, _)| match id {
            Delimiter::Condition(label, parent) if mask.allows(*parent) => Some(*label),
            _ => None,
        })
    }

    pub(super) fn expose(&mut self, caller: &Self, mask: &Mask) {
        if matches!(mask.as_ref(), Permission::Hidden) {
            return;
        }
        for (owner, m, scopes) in &caller.frames {
            if !self.frames.iter().any(|(id, _, _)| id == owner) {
                self.frames
                    .edit()
                    .push((*owner, meet(m, mask), scopes.clone()));
            }
        }
    }
}

#[derive(Clone)]
pub(in super::super) struct Callback {
    pub(in super::super) callee: Data,
    window: Window,
    // Inverse crossings of function-valued inputs (§10.3.4). The same
    // live stamp always denotes the same grant, even after forwarding.
    credits: Vec<Rc<Window>>,
    // Applies only while carried as a declared data field (§5.4).
    field_mask: Option<Mask>,
    pub(in super::super) quantified: bool,
    // The input and the output, with the module that wrote the boundary.
    // Its rules convert the values, wherever the function is called.
    checks: Vec<(Option<Endpoint>, Option<Endpoint>, casts::Module)>,
    // An endpoint-only value view has no crossing of its own.
    stored_view: bool,
}

// §7.3. A returned callback can cross the same boundary twice.
// Retain the previous mask as well as the previous visibility: a
// meet with Hidden cannot be inverted by examining the mask alone.
#[derive(Clone)]
struct Window {
    at: usize,
    origin: Visibility,
    mask: Mask,
    grant: Mask,
    // This one boundary, before meeting earlier permissions. A new
    // callback at the same formal parameter has a different prefix.
    annotation: Option<Mask>,
    previous: Option<Rc<Window>>,
}

impl Visibility {
    fn restore(&self, inverse: &[Rc<Window>]) -> Option<Self> {
        if inverse.is_empty() || self.suspended.is_none() {
            return None;
        }
        let mut restored = self.clone();
        let mut credits = inverse.iter().map(|w| w.at).collect::<Vec<_>>();
        while let Some(prior) = &restored.suspended {
            // Repay one occurrence, keeping all unrelated crossings.
            let Some(i) = credits.iter().rposition(|&id| id == prior.barrier) else {
                break;
            };
            credits.remove(i);
            let outside = &prior.outside;
            let mut frames = outside.frames.clone();
            frames.edit().extend(
                restored
                    .frames
                    .iter()
                    .filter(|(id, ..)| !outside.frames.iter().any(|(old, ..)| id == old))
                    .cloned(),
            );
            restored.frames = frames;
            restored.suspended = outside.suspended.clone();
        }
        #[cfg(test)]
        certificate::restore(self, inverse, &restored, &credits);
        (credits.len() != inverse.len()).then_some(restored)
    }

    fn suspend(&self, barriers: &[&Window]) -> Option<Rc<Suspended>> {
        // Only delimiters installed under this scope could require an
        // inverse crossing, even among the temporarily hidden frames.
        let mut pending = barriers.iter().copied().filter(|w| {
            std::iter::successors(Some(self), |v| v.suspended.as_ref().map(|g| &g.outside))
                .any(|v| v.frames.iter().any(|(_, _, at)| at.contains(&w.at)))
        });
        #[cfg(test)]
        let selected = pending.clone().collect::<Vec<_>>();
        // A nested call can repay the inner crossing before a captured
        // value repays the outer one. Keep each intermediate offer.
        let Some(mut prev) = pending.next() else {
            #[cfg(test)]
            certificate::pending(self, barriers, &selected, self.suspended.as_deref());
            return self.suspended.clone();
        };
        let mut outside = self.clone();
        for w in pending {
            let mut next = outside.clone();
            for (_, mask, at) in next.frames.edit() {
                if at.contains(&prev.at) {
                    *mask = meet(mask, &prev.grant);
                }
            }
            next.suspended = Some(Rc::new(Suspended {
                barrier: prev.at,
                #[cfg(test)]
                grant: prev.grant.clone(),
                outside,
            }));
            outside = next;
            prev = w;
        }
        let result = Rc::new(Suspended {
            barrier: prev.at,
            #[cfg(test)]
            grant: prev.grant.clone(),
            outside,
        });
        #[cfg(test)]
        certificate::pending(self, barriers, &selected, Some(&result));
        Some(result)
    }
}

impl Window {
    fn body(&self, source: &Visibility, barriers: &[&Window]) -> Visibility {
        let mut visible = self.visible(source);
        visible.suspended = source.suspend(barriers);
        visible
    }

    fn visible(&self, caller: &Visibility) -> Visibility {
        let mut result = self.origin.clone();
        result.scopes.clone_from(&caller.scopes);
        if caller.scopes.contains(&self.at) {
            result.guards.edit().push((self.at, self.grant.clone()));
        }
        for (id, mask, installed) in &caller.frames {
            if result.frames.iter().any(|(prior, _, _)| prior == id) {
                continue;
            }
            let mut offered = mask.clone();
            let mut cursor = Some(self);
            while let Some(window) = cursor {
                // An operation packet or recursive installation may have
                // no lexical parameter scope. Keep its original restriction.
                if visibility::keep(caller.scopes.contains(&window.at), || {
                    installed.contains(&window.at)
                }) {
                    offered = meet(&offered, &window.grant);
                }
                cursor = window.previous.as_deref();
            }
            if !matches!(*offered, Permission::Hidden) {
                result.frames.edit().push((*id, offered, installed.clone()));
            }
        }
        #[cfg(test)]
        certificate::window(self, caller, &result);
        result
    }
}

#[derive(Clone, Copy)]
enum FieldOrigin<'a> {
    Plain,
    Declared,
    Positional(&'a Tag, usize),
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
            Self::Restricted(k, f) => match f.selected_target(target) {
                Self::Handler(spec, mut bound) => {
                    Rc::make_mut(bound.get_or_insert_with(Rc::default))
                        .weak
                        .get_or_insert(*k);
                    Self::Handler(spec, bound)
                }
                v => Self::Restricted(*k, Rc::new(v)),
            },
            Self::Callback(c) => {
                let mut next = (**c).clone();
                next.callee = c.callee.selected_target(target);
                if next.checks.is_empty()
                    && let Self::Handler(spec, mut bound) = next.callee
                {
                    let caller = Env {
                        visible: next.window.origin,
                        ..Env::default()
                    };
                    Bound::protect_arms(&mut bound, &caller, next.window.mask);
                    return Self::Handler(spec, bound);
                }
                Self::Callback(Rc::new(next))
            }
            Self::Closure(_) => target,
            _ => unreachable!("target_slot only descends through callable wrappers"),
        }
    }

    pub(in super::super) fn dispatchable(&self) -> bool {
        self.callable() || matches!(self, Self::Handler(..))
    }

    pub(in super::super) fn callable(&self) -> bool {
        matches!(
            self,
            Self::Function(_)
                | Self::ReferenceGet(_)
                | Self::ReferenceRun(_)
                | Self::CheckedUpdate(..)
                | Self::CheckedRun(..)
                | Self::SelectedRun(..)
                | Self::Parser(_)
                | Self::RuleAction(_)
                | Self::Operation(..)
                | Self::Partial(_)
                | Self::Constructor(..)
                | Self::Fold(_)
                | Self::Keyed(_, _)
                | Self::Closure(_)
                | Self::ReturnedArgs(..)
                | Self::Resume(_)
                | Self::Lambda(..)
                | Self::Thunk(..)
                | Self::Restricted(..)
                | Self::Callback(_)
        )
    }

    // A closure in a list row retains its captures and grant. It
    // cannot be flattened into the scalar slots of a column.
    pub(in super::super) fn callable_row(&self) -> bool {
        match self {
            Self::Record(_, fields) => fields.values().any(Self::callable_row),
            Self::Tuple(_) | Self::List(_) => self.elements().iter().any(Self::callable_row),
            Self::Symbol(_, Some(x)) => x.callable_row(),
            Self::Optional(pair) => pair.1.callable_row(),
            _ => self.callable(),
        }
    }

    // The three boundary walks below leave these values alone. Scan once
    // before requesting a mutable view: a read of a shared record should
    // not duplicate all its fields just to pass through a function.
    fn inert_product(&self) -> bool {
        match self {
            Self::Scalar(..)
            | Self::Inferred(..)
            | Self::Sequence(_)
            | Self::Columns(_)
            | Self::Pending(_) => true,
            Self::Record(_, fields) => fields.values().all(Self::inert_product),
            Self::Tuple(_) | Self::List(_) | Self::Constructor(..) => {
                self.elements().iter().all(Self::inert_product)
            }
            Self::ListView(xs) => xs.inert_product(),
            Self::Symbol(_, Some(arg)) => arg.inert_product(),
            Self::Optional(pair) => pair.1.inert_product(),
            _ => false,
        }
    }

    fn fields_mut(&mut self, visit: &mut impl FnMut(&mut Data, FieldOrigin<'_>)) {
        if !self.inert_product() {
            self.visit_fields(FieldOrigin::Plain, visit);
        }
    }

    fn visit_fields(
        &mut self,
        origin: FieldOrigin<'_>,
        visit: &mut impl FnMut(&mut Data, FieldOrigin<'_>),
    ) {
        use FieldOrigin::*;
        match self {
            Self::Record(owner, fields) => {
                let field = if owner.is_some() { Declared } else { origin };
                for item in Rc::make_mut(fields).values_mut() {
                    item.visit_fields(field, visit);
                }
            }
            Self::ListView(xs) => Rc::make_mut(xs).visit_fields(Plain, visit),
            Self::Tuple(_) | Self::List(_) | Self::Constructor(..) => {
                for item in self.elements_mut() {
                    item.visit_fields(Plain, visit);
                }
            }
            Self::Symbol(tag @ Tag::Enum(_), Some(arg)) => {
                // §5.4, PayloadGrants.select_iff. More than one
                // positional field travels as a single tuple. Consult
                // the declaration at each position before admitting it.
                let arg = Rc::make_mut(arg);
                match arg {
                    Self::Tuple(_) => {
                        for (i, item) in arg.elements_mut().iter_mut().enumerate() {
                            item.visit_fields(Positional(tag, i), visit);
                        }
                    }
                    Self::Record(None, _) => arg.visit_fields(Declared, visit),
                    _ => arg.visit_fields(Positional(tag, 0), visit),
                }
            }
            Self::Symbol(_, Some(arg)) => Rc::make_mut(arg).visit_fields(Plain, visit),
            Self::Optional(pair) => Rc::make_mut(pair).1.visit_fields(Plain, visit),
            v => visit(v, origin),
        }
    }

    fn protect_fields(
        &mut self,
        caller: &Env,
        next: &mut usize,
        declared: impl Fn(&Tag, usize) -> bool,
    ) {
        self.fields_mut(&mut |value, origin| match value {
            Self::Packed(xs) => {
                Rc::make_mut(xs)
                    .origin
                    .get_or_insert_with(|| PacketOrigin::capture(caller, next));
            }
            Self::Variant(_, origin) => {
                origin.get_or_insert_with(|| PacketOrigin::capture(caller, next));
            }
            Self::Handler(spec, bound) if spec.parameters.unary() && spec.queue.is_none() => {
                Bound::protect_arms(bound, caller, Rc::new(Permission::Hidden));
            }
            v if v.callable() => {
                let visible = match origin {
                    FieldOrigin::Plain => false,
                    FieldOrigin::Declared => true,
                    FieldOrigin::Positional(tag, i) => declared(tag, i),
                };
                let mask = match v {
                    Self::Callback(cb) if visible => cb.field_mask.clone(),
                    _ => None,
                }
                .unwrap_or_else(|| Rc::new(Permission::Hidden));
                let cb = Callback::cross(caller, v.clone(), mask, next);
                *v = Data::Callback(Rc::new(cb));
            }
            _ => (),
        });
    }

    // ReturnedVisibility.pop_cancel / caller_kept. Only pop a contiguous
    // prefix; keep the first live window and everything behind it.
    pub(in super::super) fn release_while(
        &mut self,
        effects: &mut Effects,
        leaving: &impl Fn(usize) -> bool,
    ) {
        self.fields_mut(&mut |value, _| match value {
            Self::Variant(slot, origin) => {
                PacketOrigin::release(origin, leaving);
                effects.release_tree(*slot, leaving)
            }
            Self::Packed(xs) => {
                PacketOrigin::release(&mut Rc::make_mut(xs).origin, leaving);
                effects.release_tree(xs.array, leaving)
            }
            v => v.release_callback(leaving),
        });
    }

    fn release_callback(&mut self, leaving: &impl Fn(usize) -> bool) {
        match self {
            Self::Restricted(_, v) => Rc::make_mut(v).release_callback(leaving),
            Self::Callback(f) if leaving(f.window.at) => {
                let f = Rc::make_mut(f);
                while leaving(f.window.at) {
                    if let Some(prior) = f.window.previous.take() {
                        f.window = Rc::unwrap_or_clone(prior);
                    } else if f.checks.is_empty() && f.credits.is_empty() {
                        *self = f.callee.clone();
                        break;
                    } else {
                        // An annotated arrow still checks the value ports.
                        f.window.at = 0;
                        f.window.origin = Visibility::default();
                        f.window.mask = Rc::new(Permission::Glob);
                        f.window.grant = f.window.mask.clone();
                        if f.stored_view && f.field_mask.is_none() {
                            f.window.annotation = None;
                        }
                        break;
                    }
                }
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

enum Passage {
    Argument,
    Result,
}

impl Callback {
    // Only the bare forwarding boundary can be cancelled when
    // rebuilding the original tree. A conversion, grant, inverse
    // crossing or earlier window still belongs to the new site.
    pub(super) fn forwarded_tree_field(&self) -> Option<usize> {
        let Data::Closure(from) = self.callee else {
            return None;
        };
        (self.window.previous.is_none()
            && self.window.annotation.is_none()
            && !self.stored_view
            && !self.quantified
            && self.checks.is_empty()
            && self.credits.is_empty()
            && self.field_mask.is_none()
            && matches!(*self.window.mask, Permission::Hidden))
        .then_some(from)
    }

    pub(super) fn has_credits(&self) -> bool {
        !self.credits.is_empty()
    }

    fn same_credits(&self, other: &Self) -> bool {
        self.credits
            .iter()
            .map(|w| w.at)
            .eq(other.credits.iter().map(|w| w.at))
    }

    fn plain(callee: Data) -> Self {
        Self {
            callee,
            window: Window {
                at: 0,
                origin: Visibility::default(),
                mask: Rc::new(Permission::Glob),
                grant: Rc::new(Permission::Glob),
                annotation: None,
                previous: None,
            },
            checks: Vec::new(),
            credits: Vec::new(),
            field_mask: None,
            quantified: false,
            stored_view: false,
        }
    }

    // An embedded recognizer inspects only input. No callback or
    // parse operation runs. Calling this value as a function still
    // uses its original window and any boundary checks.
    pub(in super::super) fn pure_recognizer(
        &self,
    ) -> Option<std::sync::Arc<crate::recursive::branch::recognizer::Rule>> {
        if self.checks.is_empty()
            && self.credits.is_empty()
            && let Data::Parser(rule) = &self.callee
        {
            return Some(rule.clone());
        }
        None
    }

    pub(in super::super) fn neutral_stored_view(&self) -> bool {
        self.stored_view
            && self.window.at == 0
            && self.window.previous.is_none()
            && self.window.annotation.is_none()
            && self.field_mask.is_none()
            && matches!(*self.window.mask, Permission::Glob)
            && matches!(*self.window.grant, Permission::Glob)
            && self.window.origin.frames.is_empty()
            && self.window.origin.scopes.is_empty()
            && self.window.origin.guards.is_empty()
            && self.window.origin.suspended.is_none()
    }

    fn visible(&self, caller: &Visibility) -> Visibility {
        if self.neutral_stored_view() {
            caller.clone()
        } else {
            self.window.visible(caller)
        }
    }

    // While q's returned closure runs, the caller's new handlers are hidden.
    // If it calls a captured argument, replay the caller's frames only
    // across matching inverse layers. The argument's own masks still
    // apply, and nested delimiters stay in installation order.
    fn body(&self, caller: &Visibility, barriers: &[&Window]) -> Visibility {
        if self.neutral_stored_view() {
            // Preserve guards and suspended callers as well as the live
            // frames. A value ascription has not travelled through a
            // parameter, even when the original value later does.
            let mut visible = caller
                .restore(&self.credits)
                .unwrap_or_else(|| caller.clone());
            visible.suspended = visible.suspend(barriers);
            return visible;
        }
        if let Some(source) = caller.restore(&self.credits) {
            // Partial grants can leave a stale mask in the origin. Only
            // reconsider a copy of the same pre-restoration offer. An
            // independently narrower lexical permission still wins.
            let mut window = self.window.clone();
            window.origin.frames.edit().retain(|entry| {
                !caller.frames.contains(entry)
                    || !source
                        .frames
                        .iter()
                        .any(|(id, mask, at)| *id == entry.0 && *mask != entry.1 && *at == entry.2)
            });
            window.body(&source, barriers)
        } else {
            self.window.body(caller, barriers)
        }
    }

    // V_d(f)(x) = C_d(f(C_opposite(d)(x))). Cross each callable in
    // the input in reverse. On return an input crossing cancels, while
    // code from the callback gets its original protection, in order.
    fn transfer(value: &mut Data, barriers: &[&Window], inverse: &[&Window], passage: Passage) {
        if barriers.is_empty() && inverse.is_empty() {
            return;
        }
        value.fields_mut(&mut |v, _| {
            let mut cb = match v {
                Data::Callback(cb) => (**cb).clone(),
                _ if v.callable() => Self::plain(v.clone()),
                _ => return,
            };
            #[cfg(test)]
            let prior = certificate::state(&cb);
            // SignedCallback.incoming/outgoing. An inverse crossing
            // guards the next function argument and releases its result.
            let (release, guard) = match passage {
                Passage::Argument => (barriers, inverse),
                Passage::Result => (inverse, barriers),
            };
            cb.credits
                .extend(release.iter().map(|w| Rc::new((*w).clone())));
            for w in guard.iter().rev() {
                if let Some(pos) = cb.credits.iter().rposition(|c| c.at == w.at) {
                    cb.credits.remove(pos);
                    continue;
                }
                cb.window = Window {
                    at: w.at,
                    origin: cb.visible(&w.origin),
                    mask: meet(&cb.window.mask, &w.grant),
                    grant: w.grant.clone(),
                    previous: (cb.window.at != 0).then(|| Rc::new(cb.window)),
                    annotation: None,
                };
            }
            #[cfg(test)]
            certificate::transfer(prior, barriers, inverse, &passage, &cb);
            *v = if cb.credits.is_empty() && cb.checks.is_empty() && cb.window.at == 0 {
                cb.callee
            } else {
                Data::Callback(Rc::new(cb))
            };
        });
    }

    pub(super) fn at_call(&mut self, env: &Env) {
        self.window.origin = env.visible.clone();
    }

    pub(super) fn installed_at(&mut self, owner: usize, slot: usize, grant: Mask) {
        let origin = &mut self.window.origin;
        origin.frames.edit().push((
            Delimiter::Installation(owner, slot),
            grant,
            origin.scopes.clone(),
        ));
    }

    pub(super) fn boundary(&self) -> Mask {
        self.window
            .annotation
            .clone()
            .unwrap_or_else(|| Rc::new(Permission::Hidden))
    }

    // A new lambda crosses only this parameter. The older callback
    // captured in its environment retains its own earlier boundaries.
    pub(super) fn fresh(&self, at: &Env, lambda: Data, next: &mut usize) -> Data {
        let mut f = Self::cross(at, lambda, self.boundary(), next);
        if self.window.annotation.is_some() {
            f.window.annotation.clone_from(&self.window.annotation);
            f.checks.extend(self.checks.last().cloned());
        }
        Data::Callback(Rc::new(f))
    }

    pub(super) fn unit_thunk(&self) -> bool {
        matches!(
            self.checks.as_slice(),
            [(Some(Endpoint::Port(Ty::Unit)), None, _)]
        )
    }

    // Share dispatch only for first-crossing unit-to-scalar callbacks
    // that do not expose receiving handlers. The signed row checker,
    // not the mask, determines which operations their code can perform.
    pub(super) fn initial_scalar_callback(&self) -> bool {
        let no_grant = |p: &Permission| match p {
            Permission::Hidden => true,
            Permission::Only(ids) => ids.is_empty(),
            Permission::Glob => false,
        };
        self.window.previous.is_none()
            && no_grant(&self.window.mask)
            && self.window.annotation.as_deref().is_some_and(no_grant)
            && self.unit_scalar()
    }

    fn unit_scalar(&self) -> bool {
        matches!(
            self.checks.as_slice(),
            [(
                Some(Endpoint::Port(Ty::Unit)),
                Some(Endpoint::Port(Ty::Scalar(_))),
                _
            )]
        )
    }

    // The table selects a concrete closure before its single strict
    // argument is supplied. A missing endpoint adds no conversion.
    pub(super) fn ordinary_callback(&self) -> bool {
        let scalar = |t: &Option<Endpoint>| matches!(t, None | Some(Endpoint::Port(Ty::Scalar(_))));
        self.window.previous.is_none()
            && self.callee.concrete_unary_value()
            && !self.callee.concrete_unit_thunk()
            && match self.checks.as_slice() {
                [] => true,
                [(a, b, _)] => scalar(a) && scalar(b),
                _ => false,
            }
    }

    pub(super) fn rotating_value(&self) -> bool {
        self.initial_implicit_unit_callback()
            || (self.window.previous.is_none() && (self.unit_thunk() || self.unit_scalar()))
            || self.ordinary_callback()
    }

    pub(super) fn same_hidden_unit_contract(&self, wrapper: &Self) -> bool {
        self.initial_scalar_callback()
            && wrapper.initial_scalar_callback()
            && self.same_credits(wrapper)
            && !self.quantified
            && !wrapper.quantified
            && self.field_mask.is_none()
            && wrapper.field_mask.is_none()
            && self.stored_view == wrapper.stored_view
            && self.checks == wrapper.checks
    }

    // An implicit unit parameter has no runtime port annotations,
    // but it is still protected. Select from its concrete lexical
    // closures and keep the same mask and visibility at transfer.
    pub(super) fn initial_implicit_unit_callback(&self) -> bool {
        self.window.previous.is_none()
            && self.window.annotation.is_none()
            && matches!(&*self.window.mask, Permission::Hidden)
            && self.checks.is_empty()
            && self.callee.concrete_unit_thunk()
    }

    // Rebuilding the same record can add copies of the same field
    // check. Distinct live crossings, captures or grants cannot use
    // the old accumulator's callback.
    pub(in super::super) fn same_field(&self, other: &Self) -> bool {
        let same_body = match (&self.callee, &other.callee) {
            (Data::Function(a), Data::Function(b)) => Rc::ptr_eq(a, b),
            (Data::Partial(a), Data::Partial(b)) => Rc::ptr_eq(a, b),
            (Data::Lambda(a, an, i), Data::Lambda(b, bn, j)) => {
                an == bn && i == j && Rc::ptr_eq(a, b)
            }
            (Data::Closure(a), Data::Closure(b)) => a == b,
            _ => false,
        };
        same_body
            && self.window.at == other.window.at
            && self.window.mask == other.window.mask
            && self.window.grant == other.window.grant
            && self.window.annotation == other.window.annotation
            && self.same_credits(other)
            && self.field_mask == other.field_mask
            && self.quantified == other.quantified
            && self.stored_view == other.stored_view
            && (self.checks == other.checks
                || self.checks.first().is_some_and(|ty| {
                    !other.checks.is_empty()
                        && self.checks.iter().chain(&other.checks).all(|t| t == ty)
                }))
    }

    // FoldCallback.same_call. Two branches can install different handlers
    // at the same stamp. Check the origin and shared history as well as
    // the back-edge invariant before reusing either field.
    pub(in super::super) fn same_join_field(&self, other: &Self) -> bool {
        let (a, b) = (&self.window, &other.window);
        self.same_field(other)
            && a.origin.frames[..] == b.origin.frames[..]
            && a.origin.guards[..] == b.origin.guards[..]
            && a.origin.scopes == b.origin.scopes
            && a.origin.suspended.as_ref().map(Rc::as_ptr)
                == b.origin.suspended.as_ref().map(Rc::as_ptr)
            && a.previous.as_ref().map(Rc::as_ptr) == b.previous.as_ref().map(Rc::as_ptr)
            && self
                .credits
                .iter()
                .map(Rc::as_ptr)
                .eq(other.credits.iter().map(Rc::as_ptr))
            && (self.checks.len() == other.checks.len()
                || self.checks.first().is_some_and(|(input, output, _)| {
                    input.iter().chain(output).all(Endpoint::repeatable)
                }))
    }

    // Forwarding through the same signature can repeat a check.
    // Both the entry scope and permissions for future handlers must agree.
    pub(super) fn interchangeable(&self, other: &Self, env: &Env, effects: &Effects) -> bool {
        let scope = |f: &Self| f.visible(&env.visible);
        self.stored_view == other.stored_view
            && self.same_credits(other)
            && self.field_mask == other.field_mask
            && self.checks.first().map_or_else(
                || other.checks.is_empty(),
                |ty| {
                    !other.checks.is_empty()
                        && self
                            .checks
                            .iter()
                            .chain(&other.checks)
                            .all(|other| other == ty)
                },
            )
            && effects.catalog.ops.iter().all(|s| {
                self.window.mask.allows(s.mark.parent) == other.window.mask.allows(s.mark.parent)
            })
            && effects.same_visibility(&scope(self), &scope(other))
    }

    pub(super) fn packet(
        env: &Env,
        arg: Data,
        permission: Permission,
        next: &mut usize,
        checks: (Option<Ty>, Option<Ty>),
        module: casts::Module,
    ) -> Data {
        let mask = Rc::new(permission);
        let mut cb = Self::cross(env, arg, mask.clone(), next);
        cb.window.annotation = Some(mask);
        let [input, output] = [checks.0, checks.1].map(|ty| ty.map(Endpoint::Port));
        cb.checks.push((input, output, module));
        Data::Callback(Rc::new(cb))
    }

    fn cross(caller: &Env, arg: Data, mask: Mask, next: &mut usize) -> Self {
        *next += 1;
        if let Data::Callback(f) = arg {
            let mut f = Rc::unwrap_or_clone(f);
            let neutral = f.neutral_stored_view();
            let origin = f.visible(&caller.visible);
            if neutral {
                f.callee = f.callee.protected(caller);
            }
            f.window = Window {
                at: *next,
                origin,
                mask: meet(&f.window.mask, &mask),
                grant: mask,
                annotation: None,
                previous: (!neutral).then(|| Rc::new(f.window)),
            };
            return f;
        }
        Self {
            callee: arg.protected(caller),
            window: Window {
                at: *next,
                origin: caller.visible.clone(),
                grant: mask.clone(),
                mask,
                annotation: None,
                previous: None,
            },
            field_mask: None,
            quantified: false,
            credits: Vec::new(),
            checks: Vec::new(),
            stored_view: false,
        }
    }
}

// A callback can pass an entire nominal value. The scalar packet ABI
// for an operation's single-field reply wrapper would lose its owner.
#[derive(Clone, PartialEq, Eq)]
enum Endpoint {
    // An ascription of the residual callable, checked when this argument
    // has been supplied. Its leading row belongs to this call.
    Returned(Node),
    Supplied(Rc<rows::Expected>),
    Top,
    Port(Ty),
    Structure(usize),
    Enum(usize),
}

impl Endpoint {
    // callback_value returns a value at the same endpoint on a second
    // check. Scalars have the exact tag and lists are already pinned.
    // Higher-order endpoints can instead wrap a callable again.
    fn repeatable(&self) -> bool {
        matches!(
            self,
            Self::Top
                | Self::Structure(_)
                | Self::Enum(_)
                | Self::Port(Ty::Unit | Ty::Scalar(_) | Ty::List(_))
        )
    }
}

// The parser stores the arrow on its input type node, and a result row
// on the output node. Peel only transparent groups in these endpoints;
// the row still belongs to the original arrow, not an inner group.
struct StoredArrowParts {
    input: Node,
    // A terminal scalar endpoint or a further arrow on the result node.
    output: Option<Node>,
    result: Node,
}

struct StoredSignature {
    parts: StoredArrowParts,
    input: Endpoint,
    output: Endpoint,
    limit: Option<(Node, Permission)>,
}

impl StoredArrowParts {
    fn returns_arrow(result: &Node) -> bool {
        product::transparent_type_group(result, true)
            .as_ref()
            .unwrap_or(result)
            .last_child()
            .is_some_and(|n| n.kind() == K::TypeArrowTail)
    }

    fn endpoint(node: &Node, tail: K) -> Option<Node> {
        let mut parts = after_path(node).filter(|n| n.kind() != tail && n.kind() != K::BracketRow);
        let Some(group) = parts.next() else {
            return Some(node.clone());
        };
        if parts.next().is_some()
            || group.kind() != K::ParenthesizedTypeGroup
            || product::comma(&group)
            || tokens(node).next().is_some()
        {
            return None;
        }
        if group.first_child().is_none() {
            return Some(node.clone());
        }
        let written = one(&group, K::TypeExpression).ok()?;
        let leaf = product::transparent_type_group(&written, false).unwrap_or(written);
        // A group at a scalar endpoint may still denote unit. Do not
        // accept a nested row, function input or composite as a scalar.
        if let Some(child) = after_path(&leaf).next() {
            if child.kind() != K::ParenthesizedTypeGroup
                || child.first_child().is_some()
                || product::comma(&child)
                || leaf.children().count() != 1
                || tokens(&leaf).next().is_some()
            {
                return None;
            }
        }
        Some(leaf)
    }

    fn read(ty: &Node) -> Option<Self> {
        let core = product::transparent_type_group(ty, true).unwrap_or_else(|| ty.clone());
        let arrow = core.last_child().filter(|n| n.kind() == K::TypeArrowTail)?;
        let result = one(&arrow, K::TypeExpression).ok()?;
        if rows::annotation(&result)
            .as_ref()
            .is_some_and(Catalog::row_parameter)
            || !tokens(&arrow).map(|t| t.kind()).eq([K::Arrow])
        {
            return None;
        }
        let input = Self::endpoint(&core, K::TypeArrowTail)?;
        let output = if Self::returns_arrow(&result) {
            None
        } else {
            Some(Self::endpoint(&result, K::BracketRow)?)
        };
        Some(Self {
            input,
            output,
            result,
        })
    }
}

// Only declaration facts belong here. Handlers, crossed boundaries and
// argument checks are installed separately at every invocation.
#[derive(Clone)]
pub(in super::super) struct Parameter {
    name: smol_str::SmolStr,
    aliases: Vec<String>,
    mode: ParameterMode,
}

#[derive(Clone)]
enum ParameterMode {
    Plain,
    Annotated(Node),
    Tagged(symbols::Parameter),
    Computation(Node),
    Function(Option<Endpoint>, Option<Endpoint>, Mask),
}

struct Signature {
    input: Option<Endpoint>,
    output: Option<Endpoint>,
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
        // A later arm may return a handler. Retain the unforced syntax
        // until the tag selects its argument contract.
        if self.effects.returns.contains(root) {
            return Some(slot);
        }
        if self.effects.families.contains(&root) {
            return None; // recursive thunk calls have a unit argument
        }
        let arms = self.effects.closures.get(&root)?;
        let early = arms
            .iter()
            .any(|v| v.body.target_slot().is_some() || v.body.needs_syntax(c_style));
        if early && self.effects.returns.linked(root) && self.strict_targets(root, c_style) {
            return None;
        }
        early.then_some(slot)
    }

    pub(super) fn saved_cell(&self, tag: usize, offset: usize) -> Option<usize> {
        use crate::recursive::branch::handlers::{Closing, Source};
        let Step::Handler(op) = self.steps.get(tag)? else {
            return None;
        };
        let Control::Closing(Closing::Pack { layout, .. } | Closing::Recipe { layout }) =
            op.as_ref()
        else {
            return None;
        };
        let Source::Cell(from) = layout.get(offset)? else {
            return None;
        };
        Some(*from)
    }

    // A step may return its input through a protected callback. The
    // nested slot in that tag is relative to its packet. Walk the saved
    // layouts once before deciding whether we have to preserve syntax.
    // A recursive link with only strict leaves can use call_returned.
    fn strict_targets(&self, root: usize, c_style: bool) -> bool {
        let mut seen = std::collections::HashSet::new();
        let mut todo = vec![root];
        let mut leaf = false;
        while let Some(i) = todo.pop() {
            if !seen.insert(i) {
                continue;
            }
            let Some(arms) = self.effects.closures.get(&i) else {
                return false;
            };
            if arms.is_empty() || self.effects.returns.contains(i) {
                return false;
            }
            for arm in arms.iter() {
                if let Some(offset) = arm.body.target_slot() {
                    let Some(from) = self.saved_cell(arm.tag, offset) else {
                        return false;
                    };
                    todo.push(self.effects.origin(from));
                } else if arm.body.needs_syntax(c_style) {
                    return false;
                } else {
                    leaf = true;
                }
            }
        }
        leaf
    }

    // The payload is unpacked only after the VM knows its producing
    // site. Crossing another boundary must preserve the first origin.
    pub(in super::super) fn dispatch_variant(
        &mut self,
        slot: usize,
        origin: Option<Rc<PacketOrigin>>,
        site: &Node,
        mut apply: impl FnMut(&mut Self, Data) -> Check<Data>,
    ) -> Check<Data> {
        let caller = origin.map(|v| Env {
            visible: v.visible.clone(),
            ..Env::default()
        });
        self.dispatch(slot, site, |d, mut v| {
            if let Some(env) = &caller {
                d.protect_fields(env, &mut v);
            }
            apply(d, v)
        })
    }

    fn protect_fields(&mut self, env: &Env, arg: &mut Data) {
        arg.protect_fields(env, &mut self.effects.crossings, |tag, i| {
            self.attached
                .variants
                .get(tag)
                .and_then(|key| self.shapes.get(key))
                .filter(|shape| shape.positional)
                .and_then(|shape| shape.ordered.get(i)?.1.as_ref())
                .and_then(Node::last_child)
                .is_some_and(|ty| ty.kind() == K::TypeArrowTail)
        });
    }

    pub(in super::super) fn hidden_callback(&mut self, env: &Env, mut arg: Data) -> Data {
        if !self.effects.catalog.ops.is_empty() {
            self.protect_fields(env, &mut arg);
        }
        arg
    }

    pub(in super::super) fn parameter(
        &mut self,
        env: &mut Env,
        origin: &Env,
        pat: &Node,
        arg: Data,
        site: &Node,
    ) -> Check<()> {
        let plan = if let Some(plan) = self.parameters.get(pat) {
            plan.clone()
        } else {
            let Some(plan) = self.prepare_parameter(pat)? else {
                let arg = self.hidden_callback(origin, arg);
                return self.bind_argument(env, pat, arg, site);
            };
            self.parameters.insert(pat.clone(), plan.clone());
            plan
        };
        let value = match plan.mode {
            ParameterMode::Computation(ann) => self.bind_computation(&ann, arg, site)?,
            ParameterMode::Plain => self.hidden_callback(origin, arg),
            ParameterMode::Annotated(ty) => {
                let arg = self.hidden_callback(origin, arg);
                self.expect(arg, &ty, site)?
            }
            ParameterMode::Tagged(plan) => self.bind_tagged_parameter(plan, arg, site, origin)?,
            ParameterMode::Function(input, output, grant) => {
                self.callback_argument(origin, arg, site, input, output, grant)?
            }
        };
        for name in plan.aliases {
            env.insert(name, value.clone());
        }
        if plan.name != "_" {
            env.names.insert(plan.name, value);
        }
        Ok(())
    }

    pub(in super::super) fn tagged_callback(
        &mut self,
        origin: &Env,
        arg: Data,
        site: &Node,
        ty: &Node,
        arrow: Node,
    ) -> Check<Data> {
        let sig = self.callback_signature(ty, arrow, None)?;
        self.callback_argument(
            origin,
            arg,
            site,
            sig.input,
            sig.output,
            Rc::new(sig.permission),
        )
    }

    fn callback_argument(
        &mut self,
        origin: &Env,
        arg: Data,
        site: &Node,
        input: Option<Endpoint>,
        output: Option<Endpoint>,
        grant: Mask,
    ) -> Check<Data> {
        Ok(match arg {
            Data::Handler(spec, mut bound)
                if spec.parameters.unary()
                    && spec.queue.is_none()
                    && input.is_none()
                    && output.is_none() =>
            {
                Bound::protect_arms(&mut bound, origin, grant);
                Data::Handler(spec, bound)
            }
            arg if arg.callable() => {
                let mut f =
                    Callback::cross(origin, arg, grant.clone(), &mut self.effects.crossings);
                f.window.annotation = Some(grant);
                f.checks.push((input, output, self.boundary(site)));
                Data::Callback(Rc::new(f))
            }
            value => return Err(value.incompatible(site, "function")),
        })
    }

    fn prepare_parameter(&self, pat: &Node) -> Check<Option<Parameter>> {
        let Ok(bindings::BindingShape {
            head: id,
            annotation,
            aliases,
        }) = bindings::BindingShape::read_parameter(pat)
        else {
            return Ok(None);
        };
        if id.kind() != K::IdentifierPattern {
            return Ok(None);
        }
        let aliases = aliases.into_iter().map(|(name, _)| name).collect();
        if let Some(ty) = annotation {
            // Resolve the original arrow node, including its permission,
            // when only parentheses enclose the callback type.
            let ty = product::transparent_type_group(&ty, false)
                .filter(|inner| {
                    inner
                        .last_child()
                        .is_some_and(|tail| tail.kind() == K::TypeArrowTail)
                })
                .unwrap_or(ty);
            let mode = if rows::annotation(&ty).is_some() {
                ParameterMode::Computation(ty.parent().ok_or_else(|| unsupported(pat))?)
            } else if let Some(arrow) = ty.last_child().filter(|n| n.kind() == K::TypeArrowTail) {
                let Signature {
                    input,
                    output,
                    permission,
                    ..
                } = self.callback_signature(&ty, arrow, None)?;
                ParameterMode::Function(input, output, Rc::new(permission))
            } else if ty.first_child().is_none() && references::key(&id).is_none() {
                // No applied list or reference type can occur here. Leave
                // invalid names to bind_pattern, after the argument check.
                let Ok(name) = self.binding_name(&id) else {
                    return Ok(None);
                };
                let mode = if product::parameter_variable(&ty).is_some() {
                    ParameterMode::Plain
                } else {
                    ParameterMode::Annotated(ty)
                };
                return Ok(Some(Parameter {
                    name: name.into(),
                    aliases,
                    mode,
                }));
            } else if let Some(plan) = symbols::Parameter::read(self.sequence_scope(), &ty) {
                // Apply the selected payload's grant before any generic
                // hidden crossing can obscure this parameter's permission.
                ParameterMode::Tagged(plan)
            } else {
                return Ok(None);
            };
            return Ok(Some(Parameter {
                name: identifier(&id)?.into(),
                aliases,
                mode,
            }));
        }
        if references::key(&id).is_none() {
            return Ok(Some(Parameter {
                name: self.binding_name(&id)?.into(),
                aliases,
                mode: ParameterMode::Plain,
            }));
        }
        Ok(None)
    }

    // The caller can stand in another file than the written arrow.
    fn callback_signature(
        &self,
        ty: &Node,
        arrow: Node,
        bound: Option<Permission>,
    ) -> Check<Signature> {
        self.read_signature(ty, arrow, bound)
            .map_err(|e| self.locate(ty, e))
    }

    // The path of a linked structure, an enum or an alias belongs to
    // its name.
    fn endpoint_parts(&self, ty: &Node) -> std::iter::Peekable<impl Iterator<Item = Node> + use<>> {
        let linked = self
            .link
            .is_some_and(|link| link.endpoint_structure(ty).is_some())
            || self.annotated_enum(ty).is_some()
            || identifier(ty).is_ok_and(|name| self.types_at(ty).aliases.contains_at(ty, &name));
        ty.children()
            .filter(move |n| !linked || n.kind() != K::TypePathTail)
            .peekable()
    }

    fn read_signature(
        &self,
        ty: &Node,
        arrow: Node,
        bound: Option<Permission>,
    ) -> Check<Signature> {
        let mut parts = self.endpoint_parts(ty);
        let input_arg = parts.next_if(Ty::argument);
        if parts.next().as_ref() != Some(&arrow)
            || parts.next().is_some()
            || !tokens(&arrow).map(|t| t.kind()).eq([K::Arrow])
        {
            return Err(unsupported(ty));
        }
        let input = self.callback_type(ty, input_arg)?;
        let result = one(&arrow, K::TypeExpression)?;
        let mut parts = self.endpoint_parts(&result);
        let row = parts
            .next_if(|c| c.kind() == K::BracketRow)
            .filter(|r| !Catalog::row_parameter(r));
        let permission = if let Some(bound) = bound {
            bound
        } else {
            match &row {
                Some(r) => self.effects.catalog.permission(r)?,
                None => Permission::Hidden,
            }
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
        Self::callback_ports(self.callback_signature(ty, arrow, None)?, ty)
    }

    // An ordinary stored arrow is an ascription of the value, not a
    // function-parameter or data-field visibility boundary.
    fn stored_arrow_signature(&self, ty: &Node) -> Option<Check<StoredSignature>> {
        let parts = StoredArrowParts::read(ty)?;
        let row = rows::annotation(&parts.result);
        let endpoint = |node: &Node| -> Option<Check<Endpoint>> {
            if node
                .children()
                .any(|n| n.kind() == K::ParenthesizedTypeGroup)
                && tokens(node).next().is_none()
            {
                return Some(Ok(Endpoint::Port(Ty::Unit)));
            }
            if super::super::super::acts::variable(node).is_ok() {
                return None;
            }
            let name = identifier(node).ok()?;
            // Other well-formed annotation categories retain their own
            // checking paths. An absent simple name is a real error.
            let scope = self.types_at(node);
            if scope.top_endpoint(node)
                || scope
                    .aliases
                    .declared_at(node)
                    .is_some_and(|declared| self.types_at(&declared).top_annotation(&declared))
            {
                return Some(Ok(Endpoint::Top));
            }
            if matches!(name.as_str(), "_" | "never") {
                return None;
            }
            let resolved = match scope.aliases.scalar_endpoint_at(node, &name) {
                Ok(Some(scalar)) => scalar,
                Ok(None) => return None,
                Err(()) if has_path(node) => return None,
                Err(())
                    if scope.declared_type(&name)
                        || self
                            .attached
                            .layouts
                            .contains_key(self.annotated_layout(node, &name)) =>
                {
                    return None;
                }
                Err(()) => {
                    let mut issue = error(node, Cause::Unknown(name.into()));
                    if super::super::super::yumark::command_site(node).is_none()
                        && let Some(token) = tokens(node).next()
                    {
                        issue.range = token.text_range().into();
                    }
                    return Some(Err(issue));
                }
            };
            let port = if resolved == "unit" {
                Ty::Unit
            } else {
                Ty::Scalar(Base::from_name(resolved)?)
            };
            Some(Ok(Endpoint::Port(port)))
        };
        let output = match &parts.output {
            Some(site) => endpoint(site),
            None => Some(Ok(Endpoint::Returned(parts.result.clone()))),
        };
        let (input, output) = match (endpoint(&parts.input), output) {
            (Some(Err(e)), _) | (_, Some(Err(e))) => return Some(Err(e)),
            (Some(Ok(input)), Some(Ok(output))) => (input, output),
            _ => return None,
        };
        let limit = row
            .map(|r| self.effects.catalog.permission(&r).map(|p| (r, p)))
            .transpose();
        Some(limit.map(|limit| StoredSignature {
            parts,
            input,
            output,
            limit,
        }))
    }

    pub(in super::super) fn stored_arrow(&self, ty: &Node) -> Option<Check<rows::StoredArrow>> {
        if rows::annotation(ty).is_some() {
            return None;
        }
        self.returned_arrow(ty)
    }

    // A declaration's leading row belongs to its body. Every further
    // row is checked on the preceding arrow. Resolve the whole spine
    // before publishing any decision, including for unused declarations.
    pub(in super::super) fn returned_arrow(&self, ty: &Node) -> Option<Check<rows::StoredArrow>> {
        if !StoredArrowParts::returns_arrow(ty) {
            return None;
        }
        let mut stages = Vec::new();
        let mut ty = ty.clone();
        loop {
            let sig = match self.stored_arrow_signature(&ty)? {
                Ok(sig) => sig,
                Err(e) => return Some(Err(e)),
            };
            let input = Self::endpoint_payload(Some(sig.input), &ty).ok()??;
            stages.push(rows::StoredStage {
                ty,
                input: (sig.parts.input, input),
                limit: sig.limit,
            });
            match sig.output {
                Endpoint::Returned(next) => ty = next,
                terminal => {
                    let site = sig.parts.output?;
                    let payload = Self::endpoint_payload(Some(terminal), &site).ok()??;
                    return Some(Ok(rows::StoredArrow {
                        stages,
                        output: (site, payload),
                    }));
                }
            }
        }
    }

    pub(in super::super) fn bind_checked_arrow(
        &self,
        value: Data,
        ty: &Node,
        site: &Node,
    ) -> Check<Data> {
        self.bind_arrow_in(value, ty, site, self.boundary(site))
    }

    fn bind_arrow_in(
        &self,
        value: Data,
        ty: &Node,
        site: &Node,
        module: casts::Module,
    ) -> Check<Data> {
        if !self.decisions.binding_arrows.contains(ty) {
            return Err(unsupported(ty));
        }
        if matches!(value, Data::Never(_)) {
            return Ok(value);
        }
        if !value.callable() {
            return Err(mismatch(site));
        }
        let sig = self
            .stored_arrow_signature(ty)
            .ok_or_else(|| unsupported(ty))??;
        let check = (Some(sig.input), Some(sig.output), module);
        if let Data::Callback(mut cb) = value {
            Rc::make_mut(&mut cb).checks.push(check);
            return Ok(Data::Callback(cb));
        }
        // Keep an existing weak restriction *inside* the view: its
        // original result is observed before the public widening.
        Ok(Data::Callback(Rc::new(Callback {
            checks: vec![check],
            stored_view: true,
            ..Callback::plain(value)
        })))
    }

    pub(in super::super) fn field_endpoint(&self, ty: &Node) -> Check<Option<rows::Payload>> {
        let arg = ty.children().find(Ty::argument);
        Self::endpoint_payload(self.callback_type(ty, arg)?, ty)
    }

    // Storing a function checks its arrow. It does not introduce a new
    // handler boundary. Preserve the eventual caller's visibility and
    // keep the value checks (including numeric coercions) at each call.
    pub(in super::super) fn function_field(
        &self,
        value: Data,
        ty: &Node,
        arrow: Node,
        site: &Node,
        shape: &attached::Shape,
    ) -> Check<Data> {
        let quantified = shape.quantified(ty);
        let checked = self.decisions.field_checks.contains(site);
        if (quantified || super::super::super::acts::variable(ty).is_ok()) && !checked {
            return Err(unsupported(ty));
        }
        if !value.callable() {
            return Err(mismatch(site));
        }
        let result = one(&arrow, K::TypeExpression)?;
        if checked && self.conflicting_field_row(&value, &result, shape, site) {
            return Err(mismatch(site));
        }
        let (mut sig, field_mask) = if checked {
            // Nested arrows were checked recursively in the SCC. Only
            // first-order endpoints have a concrete runtime conversion.
            let port = |node: &Node| {
                let arg = node.children().find(Ty::argument);
                if arg
                    .as_ref()
                    .is_some_and(|a| a.descendants().any(|n| n.kind() == K::TypeArrowTail))
                    || node == &result
                        && node
                            .last_child()
                            .is_some_and(|n| n.kind() == K::TypeArrowTail)
                {
                    return Ok(None);
                }
                self.callback_type(node, arg)
            };
            let mask = rows::annotation(&result)
                .map(|row| {
                    let fields = self.effects.catalog.field_row(&row, shape)?;
                    Ok(Rc::new(Permission::Only(
                        fields.named.into_iter().map(|(_, id, _)| id).collect(),
                    )))
                })
                .transpose()?;
            (
                Signature {
                    input: port(ty)?,
                    output: port(&result)?,
                    permission: Permission::Hidden,
                    row: None,
                },
                mask,
            )
        } else if let Some(row) = rows::annotation(&result)
            && row.children().any(|n| {
                super::super::super::acts::variable(&n).is_ok_and(|k| shape.slot(&k).is_some())
            })
        {
            let fields = self.effects.catalog.field_row(&row, shape)?;
            let mask = Permission::Only(fields.named.into_iter().map(|(_, id, _)| id).collect());
            (
                self.callback_signature(ty, arrow, Some(Permission::Glob))?,
                Some(Rc::new(mask)),
            )
        } else {
            let sig = self.callback_signature(ty, arrow, None)?;
            let mask = sig.row.as_ref().map(|_| Rc::new(sig.permission.clone()));
            (sig, mask)
        };
        // The value check consumes the upper bound. The grant is used
        // only on a later crossing, meeting any previous protection.
        sig.row = None;
        let check = (sig.input.clone(), sig.output.clone(), self.boundary(site));
        if !checked {
            let callee = match &value {
                Data::Callback(cb) => &cb.callee,
                v => v,
            };
            let f = match callee {
                Data::Function(f) => f,
                // A positional constructor protects its argument before
                // storage. At index zero this is still the original arrow.
                Data::Partial(p) if p.next == 0 => p.target(),
                _ if value.callable() => return Err(unsupported(ty)),
                _ => return Err(mismatch(site)),
            };
            let scheme = f.inferred.get().ok_or_else(|| unsupported(ty))?;
            if rows::annotation(&result).is_none() {
                sig.permission = Permission::Only(Vec::new());
            }
            self.check_function_field(scheme, Self::callback_ports(sig, ty)?, ty, site)?;
        }
        if let Data::Callback(mut cb) = value {
            let inner = Rc::make_mut(&mut cb);
            inner.quantified = quantified;
            inner.field_mask = field_mask;
            inner.checks.push(check);
            return Ok(Data::Callback(cb));
        }
        Ok(Data::Callback(Rc::new(Callback {
            field_mask,
            quantified,
            checks: vec![check],
            ..Callback::plain(value)
        })))
    }

    fn endpoint_payload(v: Option<Endpoint>, ty: &Node) -> Check<Option<rows::Payload>> {
        v.map(|t| match t {
            Endpoint::Returned(_) | Endpoint::Supplied(_) => Err(unsupported(ty)),
            Endpoint::Top => Ok(rows::Payload::Top),
            Endpoint::Port(t) => t.payload().ok_or_else(|| unsupported(ty)),
            Endpoint::Structure(id) => Ok(rows::Payload::Record(id)),
            Endpoint::Enum(owner) => Ok(rows::Payload::Enum(owner)),
        })
        .transpose()
    }

    fn callback_ports(sig: Signature, ty: &Node) -> Check<rows::Callback> {
        Ok(rows::Callback {
            input: Self::endpoint_payload(sig.input, ty)?,
            output: Self::endpoint_payload(sig.output, ty)?,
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

    pub(super) fn grant(permission: Permission, row: Option<Node>) -> Check<rows::Grant> {
        let mut names = Vec::new();
        if let Some(row) = row {
            for item in row.children() {
                // Catalog::permission checked the family arity and
                // each wildcard. Preserve unobserved positions too.
                let (name, count) = Catalog::row_name(&item)?;
                names.push(name + &" _".repeat(count));
            }
            names.sort();
            names.dedup();
        }
        Ok(rows::Grant {
            permission,
            names,
            ..Default::default()
        })
    }

    fn callback_type(&self, ty: &Node, arg: Option<Node>) -> Check<Option<Endpoint>> {
        if arg.is_none() {
            if super::super::super::acts::variable(ty).is_ok() {
                return Ok(None);
            }
            let name = identifier(ty)?;
            if name == "_" {
                return Ok(None);
            }
            if self.types_at(ty).top_endpoint(ty) {
                return Ok(Some(Endpoint::Top));
            }
            if let Some(declared) = self.types_at(ty).aliases.declared_at(ty) {
                let arg = after_path(&declared).next();
                return self.callback_type(&declared, arg);
            }
            if let Some(layout) = self.attached.layouts.get(self.annotated_layout(ty, &name))
                && layout.arity == 0
            {
                return Ok(Some(Endpoint::Structure(layout.id)));
            }
            if let Some((owner, _)) = self.annotated_enum(ty)
                && self.types.layout(owner).0 == 0
            {
                return Ok(Some(Endpoint::Enum(owner)));
            }
            // The scalar reader takes an arrow for a compound type, and
            // would leave an alias of a linked input unresolved.
            if ty
                .last_child()
                .is_some_and(|n| n.kind() == K::TypeArrowTail)
                && let Ok(Some(scalar)) = self.types_at(ty).aliases.scalar_endpoint_at(ty, &name)
            {
                if scalar == "unit" {
                    return Ok(Some(Endpoint::Port(Ty::Unit)));
                }
                if let Some(base) = Base::from_name(scalar) {
                    return Ok(Some(Endpoint::Port(Ty::Scalar(base))));
                }
            }
        }
        Ty::read(&self.types, ty, arg).map(|ty| Some(Endpoint::Port(ty)))
    }

    /// The declared type of the results of `f`, where a rule can convert them.
    pub(in super::super) fn converted_output(&self, f: &Callback) -> Option<String> {
        let mut outputs = f.checks.iter().rev();
        let (_, output, module) = outputs.find(|(_, output, _)| output.is_some())?;
        self.endpoint_name(output.as_ref()?)
            .filter(|name| self.casts.mentions(*module, name))
    }

    // The names a §6.5 rule can mention.
    fn endpoint_name(&self, ty: &Endpoint) -> Option<String> {
        match *ty {
            Endpoint::Port(Ty::Scalar(base)) => Some(base.name().to_owned()),
            Endpoint::Port(Ty::Nominal(id)) | Endpoint::Structure(id) => {
                Some(self.attached.layout_by_id(id)?.0.to_string())
            }
            _ => None,
        }
    }

    // The supplied callback can be invoked in a module without
    // access to the caller's rules. Retain the argument conversion
    // on the incoming side of that particular callback.
    pub(in super::super) fn adapt_callback(&self, arg: Data, site: &Node) -> Data {
        if let Some(expected) = self.decisions.callback_inputs.get(site)
            && arg.callable()
        {
            let input = Endpoint::Supplied(expected.clone());
            return Data::Callback(Rc::new(Callback {
                checks: vec![(Some(input), None, self.boundary(site))],
                stored_view: true,
                ..Callback::plain(arg)
            }));
        }
        arg
    }

    // §6.5. An unannotated parameter has the type its body determined.
    // Convert once at the entry, so that every use sees the same value.
    pub(in super::super) fn enter_inferred(
        &mut self,
        arg: Data,
        expected: &rows::Expected,
        component: bool,
        site: &Node,
    ) -> Check<Data> {
        match (expected, arg) {
            (rows::Expected::Name(_), Data::Choice(i)) => self.each_member(i, site, |d, v| {
                d.enter_inferred(v, expected, component, site)
            }),
            (rows::Expected::Name(to), arg)
                if arg
                    .nominal()
                    .or_else(|| self.cast_source(&arg).map(Base::name))
                    .is_some_and(|from| from != to.as_ref() && self.has_cast(from, to, site)) =>
            {
                self.convert_named(arg, to, component, site)
            }
            (rows::Expected::Product(parts), Data::Tuple(xs)) => {
                let xs = xs
                    .iter()
                    .enumerate()
                    .map(|(i, x)| match parts.get(i.to_string().as_str()) {
                        Some(part) => self.enter_inferred(x.clone(), part, true, site),
                        None => Ok(x.clone()),
                    })
                    .collect::<Check<Vec<_>>>()?;
                Ok(Data::Tuple(xs.into()))
            }
            (rows::Expected::Product(parts), Data::Record(None, mut fields)) => {
                for (name, part) in parts {
                    if let Some(x) = fields.get(name).cloned() {
                        let x = self.enter_inferred(x, part, true, site)?;
                        Rc::make_mut(&mut fields).insert(name.clone(), x);
                    }
                }
                Ok(Data::Record(None, fields))
            }
            (rows::Expected::Arrow(input, output), arg) if arg.callable() => {
                let check = (
                    self.named_endpoint(input, site),
                    self.named_endpoint(output, site),
                );
                let (None, None) = check else {
                    let module = self.boundary(site);
                    return Ok(Data::Callback(Rc::new(Callback {
                        checks: vec![(check.0, check.1, module)],
                        stored_view: true,
                        ..Callback::plain(arg)
                    })));
                };
                Ok(arg)
            }
            (_, arg) => Ok(arg),
        }
    }

    // §6.3 and §6.5. The solved receiver type is the expected type of the
    // other operand. Numbers of different widths join without a rule.
    pub(in super::super) fn operand(
        &mut self,
        receiver: &Data,
        arg: Data,
        method: &Node,
        site: &Node,
    ) -> Check<Data> {
        if !self.decisions.operand_plans.contains(method) {
            return Ok(arg);
        }
        let Some(name) = receiver.nominal() else {
            return Ok(arg);
        };
        let expected = rows::Expected::Name(name.into());
        self.enter_inferred(arg, &expected, false, site)
    }

    fn named_endpoint(&self, expected: &rows::Expected, site: &Node) -> Option<Endpoint> {
        let rows::Expected::Name(name) = expected else {
            return None;
        };
        // Leave every other endpoint to the ordinary call.
        if !self.casts.mentions(self.boundary(site), name) {
            return None;
        }
        Some(match Base::from_name(name) {
            Some(base) => Endpoint::Port(Ty::Scalar(base)),
            None => Endpoint::Structure(self.attached.layouts.get(name.as_ref())?.id),
        })
    }

    fn has_cast(&self, from: &str, to: &str, site: &Node) -> bool {
        self.casts.connects(self.boundary(site), from, to)
    }

    fn callback_value(
        &mut self,
        value: Data,
        ty: &Endpoint,
        module: casts::Module,
        site: &Node,
    ) -> Check<Data> {
        if let Data::Choice(i) = value {
            return self.each_member(i, site, |d, v| d.callback_value(v, ty, module, site));
        }
        let value = if !self.casts.is_empty()
            && let Some(to) = self.endpoint_name(ty)
            && let Some(from) = value.nominal()
            && from != to
            && self.casts.connects(module, from, &to)
        {
            self.convert_in(module, value, &to, true, site)?
        } else {
            value
        };
        match *ty {
            Endpoint::Returned(ref t) => self.bind_arrow_in(value, t, site, module),
            Endpoint::Supplied(ref expected) => {
                let outer = self.writer.replace(module);
                let result = self.enter_inferred(value, expected, false, site);
                self.writer = outer;
                result
            }
            Endpoint::Top => Ok(value),
            Endpoint::Port(port) => Ok(self.typed_port(value, port, site)?.data(Some(port))),
            Endpoint::Enum(owner) => {
                if matches!(value, Data::Never(_))
                    || self.all_tags(
                        &value,
                        |tag| matches!(tag, Tag::Enum(key) if key.owner == owner),
                    )
                {
                    Ok(value)
                } else {
                    Err(mismatch(site))
                }
            }
            Endpoint::Structure(id) => {
                if matches!(value, Data::Never(_))
                    || value
                        .nominal()
                        .and_then(|name| self.attached.layouts.get(name))
                        .is_some_and(|layout| layout.id == id)
                {
                    return Ok(value);
                }
                Err(mismatch(site))
            }
        }
    }

    pub(in super::super) fn callback(
        &mut self,
        scope: apply::CallScope<'_>,
        f: &Callback,
        mut arg: Data,
        site: &Node,
    ) -> Check<Data> {
        for (input, _, module) in f.checks.iter().rev() {
            if let Some(ty) = input {
                arg = self.callback_value(arg, ty, *module, site)?;
            }
        }
        if f.neutral_stored_view() && f.credits.is_empty() {
            let mut result = self.supply_in(scope, f.callee.clone(), arg, site)?;
            for (_, output, module) in &f.checks {
                if let Some(ty) = output {
                    result = self.callback_value(result, ty, *module, site)?;
                }
            }
            return Ok(result);
        }
        let env = scope.body;
        let barriers = std::iter::successors(Some(&f.window), |w| w.previous.as_deref())
            .filter(|w| {
                visibility::active(
                    env.visible.scopes.contains(&w.at),
                    matches!(*w.grant, Permission::Glob),
                )
            })
            .collect::<Vec<_>>();
        #[cfg(test)]
        certificate::select(&f.window, &env.visible, &barriers);
        let inverse = f.credits.iter().map(Rc::as_ref).collect::<Vec<_>>();
        Callback::transfer(&mut arg, &barriers, &inverse, Passage::Argument);
        let caller = if f.neutral_stored_view() {
            // Inverse crossings can restore visibility while preserving
            // every other part of this endpoint-only invocation.
            Env {
                visible: f.body(&env.visible, &barriers),
                ..env.clone()
            }
        } else {
            Env {
                loop_label: env.loop_label,
                condition: env.condition,
                visible: f.body(&env.visible, &barriers),
                ..Env::default()
            }
        };
        let mut result = self.supply_in(
            apply::CallScope {
                body: &caller,
                ..scope
            },
            f.callee.clone(),
            arg,
            site,
        )?;
        Callback::transfer(&mut result, &barriers, &inverse, Passage::Result);
        for (_, output, module) in &f.checks {
            if let Some(ty) = output {
                result = self.callback_value(result, ty, *module, site)?;
            }
        }
        Ok(result)
    }
}

#[test]
fn inherited_frames_detach_only_on_change() {
    let mut caller = Visibility::default();
    caller.push(3);
    let mut callee = Visibility::default();
    callee.enter(&caller);
    assert!(std::ptr::eq(&caller.frames[0], &callee.frames[0]));
    callee.push(5);
    assert!(callee.admits(3, 0) && callee.admits(5, 0));
    assert!(caller.admits(3, 0) && !caller.admits(5, 0));
    caller.pop(3);
    assert!(callee.admits(3, 0) && !caller.admits(3, 0));
}

#[test]
fn inherited_guards_do_not_follow_a_new_crossing() {
    let mut caller = Visibility::default();
    caller.push(3);
    caller.cross_action(3, 1, &Rc::new(Permission::Only(vec![7])));
    let mut callee = caller.clone();
    assert!(std::ptr::eq(&caller.guards[0], &callee.guards[0]));
    callee.cross_action(3, 2, &Rc::new(Permission::Hidden));
    assert!(caller.admits(3, 7));
    assert!(!callee.admits(3, 7));
    assert!(caller.protection(7).is_empty());
    assert_eq!(&*callee.protection(7), &[2]);
    assert_eq!(&*callee.protection(8), &[1, 2]);
}

#[test]
fn callback_free_records_remain_shared() {
    let value = Data::Scalar(Base::Str, product::text("text"));
    let fields = Rc::new(Fields::from([("x".to_owned(), value)]));
    let mut item = Data::Record(None, fields.clone());
    let mut crossings = 0;
    item.protect_fields(&Env::default(), &mut crossings, |_, _| unreachable!());
    item.release_while(&mut Effects::default(), &|_| true);
    assert_eq!(crossings, 0);
    assert_eq!(Rc::strong_count(&fields), 2);
    let mut mixed = Data::Tuple([item, Data::Closure(3)].into());
    mixed.protect_fields(&Env::default(), &mut crossings, |_, _| unreachable!());
    assert!(matches!(mixed.elements()[1], Data::Callback(_)));
    assert_eq!(crossings, 1);
    mixed.release_while(&mut Effects::default(), &|_| true);
    assert!(matches!(mixed.elements()[1], Data::Closure(3)));
}

#[test]
fn joined_fields_require_the_same_handler_history() {
    let mut seed = Callback::plain(Data::Closure(3));
    seed.checks.push((None, None, casts::Module::default()));
    let mut next = seed.clone();
    next.checks.push(seed.checks[0].clone());
    assert!(next.same_join_field(&seed));

    let mut installed = next.clone();
    installed.installed_at(1, 2, Rc::new(Permission::Glob));
    assert!(!installed.same_join_field(&seed));

    let mut guarded = next.clone();
    guarded.window.previous = Some(Rc::new(seed.window.clone()));
    assert!(!guarded.same_join_field(&seed));

    next.field_mask = Some(Rc::new(Permission::Hidden));
    assert!(!next.same_join_field(&seed));
}
