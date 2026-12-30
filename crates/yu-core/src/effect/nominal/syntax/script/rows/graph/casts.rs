//! §6.5. A conversion checks a source and produces a distinct result.
//! Only expected types introduce these boundaries, never ordinary flow.
//! A structural expectation opens one boundary per component. Function
//! inputs are the only positions with the opposite direction.
use super::super::super::casts::Module;
use super::*;
use product::Product;
use std::collections::BTreeMap;
mod callbacks;
mod construction;
mod products;
#[cfg(test)]
mod role_arguments;
mod uses;

// Expected types are finite, but their ports may share recursive nominals.
const DEPTH: usize = 32;

#[derive(Clone)]
pub(super) struct Boundaries {
    rules: Rc<Casts>,
    // The module whose rules apply to the boundaries opened now.
    module: Module,
    // Enums whose parameters occur only as direct payloads.
    enums: HashSet<usize>,
    // The declared shape of an input, whose own port is shared by every
    // use of the argument.
    written: HashMap<Id, Id>,
    // Sole origins from an instantiated scheme. Never use one arm
    // of a join or an arbitrary edge of an unfinished component.
    origins: PortMap<Id>,
    forwarded: PortMap<Arrow>,
    // Before a component-wise conversion, preserve the lower
    // bounds at the same field across all arguments.
    product_inputs: PortSet,
    // An inferred field requirement is structural only at a record.
    // Keep the module of the application until the receiver is known.
    read_modules: HashMap<Id, (Module, Option<Node>)>,
    // A returned replayable argument denotes the value after its boundary,
    // not the producer used to select the record or a declared receiver.
    read_results: HashMap<Id, Id>,
    // An invocation can reopen multiple requirements for one producer.
    // Index the unique row without walking the other calls in the graph.
    read_rows: HashMap<Id, Option<Id>>,
    // The two values that meet at a branch.
    branches: HashMap<Id, [Id; 2]>,
    // Callees that an unresolved method supplies, by their port.
    methods: HashMap<Id, Callee>,
    pending: Vec<Pending>,
    trace: uses::Trace,
    construction: construction::Constructions,
}

/// A method selected after its call was read. The formal of a declared
/// method is known only then, so its arguments wait for the selection.
#[derive(Clone)]
enum Callee {
    /// Each argument and the domain of the arrow it was applied to.
    Open(Vec<Argument>),
    Known {
        input: Id,
        output: Option<Id>,
    },
}

#[derive(Clone)]
struct Argument {
    callback: Option<Node>,
    value: Id,
    domain: Id,
    module: Module,
}

#[derive(Clone, Copy)]
struct Pending {
    module: Module,
    value: Id,
    target: Id,
    side: Side,
}

/// Which end of the edge carries the written expectation.
#[derive(Clone, Copy)]
enum Side {
    /// A value enters an expected type.
    Result,
    /// An expected argument enters the domain of a supplied function.
    Input,
    /// The other operand of a method over one type. It joins the receiver
    /// at this port when no conversion applies.
    Operand(Id),
}

enum Applied {
    Converted,
    Structural,
    Disjoint,
}

enum Domain {
    Scalar(Base),
    Struct(Head),
}

impl Graph {
    /// A graph whose boundaries follow the rules of the module of `site`.
    pub(in super::super) fn with_casts(d: &Driver<'_>, site: &Node) -> Self {
        Self {
            evidence: d.evidence.clone(),
            casts: (!d.casts.is_empty()).then(|| {
                Box::new(Boundaries {
                    rules: d.casts.clone(),
                    module: d.casts.module(site),
                    enums: d.types.enums().filter(|&i| d.covariant_enum(i)).collect(),
                    written: HashMap::new(),
                    origins: PortMap::default(),
                    forwarded: PortMap::default(),
                    product_inputs: PortSet::default(),
                    read_modules: HashMap::new(),
                    read_results: HashMap::new(),
                    read_rows: HashMap::new(),
                    branches: HashMap::new(),
                    methods: HashMap::new(),
                    pending: Vec::new(),
                    trace: uses::Trace::default(),
                    construction: construction::Constructions::default(),
                })
            }),
            ..Self::with_outputs(&d.attached, &d.effects.catalog)
        }
    }

    /// Read `site` next. A component can span an inner module and the
    /// module around it.
    pub(in super::super) fn enter_module(&mut self, site: &Node) {
        if let Some(casts) = &mut self.casts {
            casts.module = casts.rules.module(site);
        }
    }

    fn module(&self) -> Module {
        self.casts.as_ref().map(|c| c.module).unwrap_or_default()
    }

    /// `rhs` is written to an element of `center`.
    pub(in super::super) fn write_element(
        &mut self,
        center: Id,
        index: Id,
        rhs: Id,
        old: Option<Id>,
    ) {
        let module = self.module();
        self.indexed_writes.push((center, index, rhs, old, module));
    }

    // Finish a boundary by the rules of the module that opened it.
    pub(super) fn in_module<T>(&mut self, module: Module, run: impl FnOnce(&mut Self) -> T) -> T {
        let Some(casts) = &mut self.casts else {
            return run(self);
        };
        let outer = std::mem::replace(&mut casts.module, module);
        let result = run(self);
        self.casts.as_mut().unwrap().module = outer;
        result
    }

    pub(in super::super) fn has_casts(&self) -> bool {
        self.casts.is_some()
    }

    fn ground_name(&self, id: Id, input: bool) -> Option<&str> {
        let written = if input { self.written(id) } else { id };
        if let Some((head, _)) = self.variants.get(&written) {
            return (head.layout.as_ref()?.arity == 0).then_some(&head.name);
        }
        // An opened input contributes only its upper bound. Reading a
        // previous argument's lower bound here would pick a cast by order.
        let b = if input {
            self.ports[id].upper?
        } else {
            self.receiver_bound(id)
        };
        let atom = b.scalars.sole_atom()?;
        (b == Bound::scalar(atom)).then_some(atom.name())
    }

    fn written(&self, id: Id) -> Id {
        let written = self.casts.as_ref().and_then(|c| c.written.get(&id));
        *written.unwrap_or(&id)
    }

    /// The port to connect to `target`. It is `value` itself when no
    /// rule can apply below the expected type.
    pub(in super::super) fn expected(&mut self, value: Id, target: Id) -> Id {
        if self.casts.is_none() || !self.convertible(target, DEPTH) {
            return value;
        }
        self.enter(value, target)
    }

    // Look only through positions with a direction. The element of a
    // list or of another recursive nominal type is invariant.
    fn convertible(&self, target: Id, depth: usize) -> bool {
        let Some(depth) = depth.checked_sub(1) else {
            return false;
        };
        if let Some(name) = self.expected_name(target) {
            let casts = self.casts.as_ref().unwrap();
            return casts.rules.mentions(casts.module, name);
        }
        if self.applied_target(target).is_some() {
            return true;
        }
        if let Some(a) = self.ports[target].arrow {
            return self.convertible(a.input, depth) || self.convertible(a.output, depth);
        }
        self.fields(target)
            .is_some_and(|xs| xs.values().any(|&x| self.convertible(x, depth)))
    }

    /// Name the shape required from an input before it is used.
    pub(in super::super) fn declared_input(&mut self, target: Id, shape: Id) {
        let shape = self.written(shape);
        if let Some(casts) = &mut self.casts {
            casts.written.insert(target, shape);
        }
    }

    /// `f` stands for a method that is still to be selected.
    pub(in super::super) fn await_method(&mut self, f: Id) {
        if let Some(casts) = &mut self.casts {
            casts.methods.insert(f, Callee::Open(Vec::new()));
        }
    }

    /// The port to connect to the domain of the arrow `a` at `f`. None
    /// while the method that decides the expected type is not selected.
    pub(super) fn expected_argument(
        &mut self,
        f: Id,
        value: Id,
        a: Arrow,
        site: Option<&Node>,
    ) -> Option<Id> {
        let module = self.module();
        let known = match self.casts.as_mut().and_then(|c| c.methods.get_mut(&f)) {
            Some(Callee::Open(arguments)) => {
                arguments.push(Argument {
                    callback: site.cloned(),
                    value,
                    domain: a.input,
                    module,
                });
                if arguments.len() == 1 {
                    self.await_method(a.output);
                }
                return None;
            }
            Some(&mut Callee::Known { input, output }) => Some((input, output)),
            None => None,
        };
        if let Some((_, Some(output))) = known {
            self.await_method(a.output);
            self.select_method(a.output, output);
        }
        let target = known
            .map(|(input, _)| input)
            .or_else(|| self.casts.as_ref()?.forwarded.get(&f).map(|a| a.input))
            .unwrap_or(a.input);
        Some(self.call_boundary(value, target, site))
    }

    /// `f` is the method at `method`. Its declared inputs become the
    /// expected types of the arguments already supplied.
    pub(in super::super) fn select_method(&mut self, f: Id, method: Id) {
        let known = self.casts.as_ref().and_then(|c| c.methods.get(&method));
        let formal = match known {
            Some(&Callee::Known { input, output }) => Some((input, output)),
            _ => self.ports[method].arrow.map(|a| (a.input, Some(a.output))),
        };
        match formal {
            Some((input, output)) => self.select_formal(f, input, output),
            None => self.release_method(f),
        }
    }

    pub(in super::super) fn select_formal(&mut self, f: Id, input: Id, output: Option<Id>) {
        let Some(arguments) = self.take_arguments(f) else {
            return;
        };
        let known = Callee::Known { input, output };
        self.casts.as_mut().unwrap().methods.insert(f, known);
        for argument in arguments {
            let checked = self.in_module(argument.module, |g| {
                g.call_boundary(argument.value, input, argument.callback.as_ref())
            });
            self.flow(checked, argument.domain);
        }
        self.select_result(f, output);
    }

    fn take_arguments(&mut self, f: Id) -> Option<Vec<Argument>> {
        let methods = &mut self.casts.as_mut()?.methods;
        if !matches!(methods.get(&f)?, Callee::Open(_)) {
            return None;
        }
        match methods.remove(&f) {
            Some(Callee::Open(arguments)) => Some(arguments),
            _ => None,
        }
    }

    fn select_result(&mut self, f: Id, method: Option<Id>) {
        if let Some(a) = self.ports[f].arrow {
            match method {
                Some(method) => self.select_method(a.output, method),
                None => self.release_method(a.output),
            }
        }
    }

    /// RoleArguments.exact. After role selection, ordinary arguments
    /// with a written target already have a conversion boundary.
    /// Connect every remaining stage before probing the result.
    pub(in super::super) fn release_role_arguments(&mut self, f: Id) {
        #[cfg(test)]
        let before = role_arguments::begin(self, f);
        self.release_method(f);
        #[cfg(test)]
        if let Some(before) = before {
            before.finish(self);
        }
    }

    /// Nothing is declared about the arguments of `f`.
    fn release_method(&mut self, f: Id) {
        let Some(arguments) = self.take_arguments(f) else {
            return;
        };
        for argument in arguments {
            self.flow(argument.value, argument.domain);
        }
        self.select_result(f, None);
    }

    /// Every method is selected. No argument may stay disconnected.
    /// Calls that still choose an omission connect their own result.
    pub(in super::super) fn release_methods(&mut self) {
        let Some(casts) = &self.casts else { return };
        let waiting = self.unsettled(std::iter::empty());
        let mut open: Vec<_> = casts
            .methods
            .iter()
            .filter(|(f, callee)| matches!(callee, Callee::Open(_)) && !waiting.contains(f))
            .map(|(&f, _)| f)
            .collect();
        open.sort_unstable();
        for f in open {
            self.release_method(f);
        }
    }

    /// The results of `selections` and of the calls that still choose an
    /// omission, with the results of applying them.
    fn unsettled(&self, selections: impl Iterator<Item = Id>) -> HashSet<Id> {
        let mut found = HashSet::new();
        for id in selections.chain(self.pending_calls.iter().map(|call| call.result)) {
            let mut stage = Some(id);
            while let Some(f) = stage.filter(|&f| found.insert(f)) {
                stage = self.ports[f].arrow.map(|a| a.output);
            }
        }
        found
    }

    /// The ports that the results of `selections` can still extend. A
    /// speculative solve would already align them with the other sources.
    pub(in super::super) fn reached(&self, selections: impl Iterator<Item = Id>) -> HashSet<Id> {
        let mut found = self.unsettled(selections);
        let mut uses: HashMap<Id, Vec<Id>> = HashMap::new();
        let bounds = self
            .product_bounds
            .iter()
            .flat_map(|(&to, from)| from.iter().map(move |&from| (from, to)));
        let defaults = self.defaults.iter().filter(|d| alternative(d));
        for (from, to) in self
            .pending
            .iter()
            .copied()
            .chain(bounds)
            .chain(defaults.map(|d| (d.from, d.to)))
        {
            uses.entry(from).or_default().push(to);
        }
        let mut work: Vec<_> = found.iter().copied().collect();
        while let Some(id) = work.pop() {
            work.extend(
                uses.get(&id)
                    .into_iter()
                    .flatten()
                    .copied()
                    .filter(|&to| found.insert(to)),
            );
        }
        found
    }

    /// §6.4. The types that meet at a receiver. None for a single type and
    /// for a value with a source that has no name or is still open.
    pub(in super::super) fn receiver_types(
        &self,
        value: Id,
        open: &HashSet<Id>,
    ) -> Option<Vec<String>> {
        let members = self.members(value)?;
        let scalar = |name: &str| Base::from_name(name);
        // Numbers of different widths are one type, the widest of them.
        let types: Vec<_> = members
            .keys()
            .filter(|&&x| {
                !members
                    .keys()
                    .any(|&y| x != y && scalar(x).zip(scalar(y)).is_some_and(|(x, y)| x.below(y)))
            })
            .map(|name| name.to_string())
            .collect();
        (types.len() > 1 && !self.has_open_source(value, open)).then_some(types)
    }

    /// §6.3. Both operands of the method at `f` have one type. A receiver
    /// of a known type makes it the expected type of the other operand.
    pub(in super::super) fn select_operand(&mut self, f: Id, receiver: Id, solved: &Self) -> bool {
        let Some(target) = self.receiver_type(receiver, solved) else {
            self.release_method(f);
            return false;
        };
        for argument in self.take_arguments(f).into_iter().flatten() {
            let side = Side::Operand(argument.domain);
            self.in_module(argument.module, |g| g.delay(argument.value, target, side));
            self.flow(target, argument.domain);
        }
        self.select_result(f, None);
        true
    }

    // A fresh port of the one type that `value` has in `solved`.
    fn receiver_type(&mut self, value: Id, solved: &Self) -> Option<Id> {
        let name = solved.ground_name(value, false)?;
        if !self.casts.as_ref()?.rules.enters(self.module(), name)
            || solved.has_open_source(value, &solved.open_sources())
        {
            return None;
        }
        if let Some(atom) = Base::from_name(name) {
            let port = self.port();
            self.require(port, Bound::scalar(atom));
            return Some(port);
        }
        let head = solved.variants.get(&value)?.0.clone();
        let args = self.port();
        self.product(args, Product::new(), false);
        Some(self.variant(head, args, false))
    }

    pub(super) fn branches(&mut self, out: Id, sources: [Id; 2]) {
        if let Some(casts) = &mut self.casts {
            casts.branches.insert(out, sources);
        }
    }

    fn fields(&self, target: Id) -> Option<Product<Id>> {
        let casts = self.casts.as_ref()?;
        let id = match self.variants.get(&target) {
            Some((head, item)) => match head.owner {
                Nominal::Enum(i) if casts.enums.contains(&i) => {
                    return Some(Product::from([(Field::Index(0), *item)]));
                }
                Nominal::MultiEnum(i) if casts.enums.contains(&i) => *item,
                Nominal::Projected(_) if covariant(head) => *item,
                _ => return None,
            },
            None => self.written(target),
        };
        self.products
            .get(&id)
            .map(|xs| (**xs).clone())
            .filter(|xs| !xs.is_empty())
    }

    fn expected_name(&self, id: Id) -> Option<&str> {
        self.ground_name(id, true)
            .or_else(|| self.ground_name(id, false))
    }

    fn applied_target(&self, target: Id) -> Option<kinds::Term> {
        let casts = self.casts.as_ref()?;
        if !casts.rules.applied(casts.module) {
            return None;
        }
        let term = self.cast_term(self.written(target), None)?;
        let kinds::Head::Known(c) = term.head else {
            return None;
        };
        casts.rules.accepts_head(casts.module, c).then_some(term)
    }

    fn writable_record_read(&self, source: Id, row: Id) -> bool {
        self.field_writes.contains(&source)
            || self.field_writes.contains(&row)
            || self.products.get(&row).is_some_and(|fields| {
                fields
                    .values()
                    .any(|field| self.field_writes.contains(field))
            })
    }

    pub(in super::super) fn record_result_source(&mut self, source: Id) -> Id {
        if self.casts.is_none() || self.field_writes.contains(&source) {
            return source;
        }
        // The ordinary arrow opens its domain before its result. Keep
        // only a unique deferred read, not an unrelated record demand.
        let Some(row) = self
            .casts
            .as_ref()
            .and_then(|c| c.read_rows.get(&source).copied().flatten())
        else {
            return source;
        };
        if self.writable_record_read(source, row) {
            return source;
        }
        if let Some(&view) = self.casts.as_ref().unwrap().read_results.get(&row) {
            return view;
        }
        let view = self.port();
        self.casts.as_mut().unwrap().read_results.insert(row, view);
        view
    }

    pub(in super::super) fn queue_record_read(&mut self, source: Id, row: Id) {
        // Another requirement for the same input is not this unique
        // returned view. Keep its ordinary origin rather than merging
        // independent converted records into one result.
        let previous_view = if let Some(casts) = &mut self.casts {
            use std::collections::hash_map::Entry;
            match casts.read_rows.entry(source) {
                Entry::Vacant(slot) => {
                    slot.insert(Some(row));
                    None
                }
                Entry::Occupied(mut slot) => {
                    let previous = slot.insert(None);
                    previous.and_then(|row| casts.read_results.remove(&row))
                }
            }
        } else {
            None
        };
        if let Some(view) = previous_view {
            self.flow(source, view);
        }
        self.pending_reads.push((source, row));
    }

    pub(in super::super) fn record_read_result(&mut self, source: Id, row: Id, value: Id) {
        let view = self.casts.as_mut().and_then(|c| {
            if c.read_rows.get(&source) == Some(&Some(row)) {
                c.read_rows.remove(&source);
            }
            c.read_results.remove(&row)
        });
        if let Some(view) = view {
            // The conversion boundary supplies the demanded scalar fields,
            // not the whole returned record. Other fields must still be
            // visible exactly as in the argument. Use the ordinary spread
            // edges so a replaced field does not also inherit its raw type.
            if source != value
                && !self.writable_record_read(source, row)
                && !self.variants.contains_key(&value)
                && self.optional.get(&value).is_none_or(|keys| keys.is_empty())
                && self.optional.get(&row).is_none_or(|keys| keys.is_empty())
                && let Some(fields) = self.products.get(&value)
                && !fields.is_empty()
                && fields.iter().all(|(key, &field)| {
                    matches!(key, Field::Name(_))
                        && self
                            .expected_name(field)
                            .and_then(Base::from_name)
                            .is_some()
                })
            {
                let fields = (**fields).clone();
                self.spread(view, source, fields);
            } else {
                self.flow(source, view);
            }
        }
    }

    // FieldArguments.exact. For a C-style call the omission plan
    // can first expose the argument in the probe. Only copy source
    // metadata for the original row, never one of the probe's ports.
    pub(in super::super) fn connect_record_read(&mut self, solved: &Graph, source: Id, row: Id) {
        let Some((module, callback)) = self
            .casts
            .as_mut()
            .and_then(|c| c.read_modules.remove(&row))
            .or_else(|| solved.casts.as_ref()?.read_modules.get(&row).cloned())
        else {
            self.record_read_result(source, row, source);
            self.flow(source, row);
            return;
        };
        let checked = self.in_module(module, |g| g.expected(source, row));
        if checked != source
            && let Some(site) = callback
            && let Some(input) = self.in_module(module, |g| g.callback_domain(row, DEPTH))
        {
            self.callback_inputs.push((site, Rc::new(input)));
        }
        self.record_read_result(source, row, checked);
        self.flow(checked, row);
    }

    // An inferred record input might instead be satisfied by a
    // declared struct. Delay only this conversion, keeping the module
    // of the application separate from the field's visibility scope.
    pub(super) fn record_call(&mut self, target: Id, callback: Option<&Node>) -> bool {
        let written = self.written(target);
        if written == target || !self.field_reads.contains_key(&written) {
            return false;
        }
        let Some(casts) = self.casts.as_mut() else {
            return false;
        };
        casts
            .read_modules
            .insert(written, (casts.module, callback.cloned()));
        true
    }

    // A direct conditional can already have two independent record
    // producers before the deferred field receiver is solved. Do not
    // demand their unconverted join merely to discover these heads.
    fn direct_record_arms(&self, value: Id) -> Option<[Id; 2]> {
        let casts = self.casts.as_ref()?;
        let &arms = casts.branches.get(&value)?;
        let port = self.ports.get(value)?;
        (port.branch_join
            && !port.top
            && !port.top_skeleton
            && arms.iter().all(|&arm| {
                self.ports
                    .get(arm)
                    .is_some_and(|p| !p.top && !p.top_skeleton)
                    && !casts.branches.contains_key(&arm)
                    && !self.variants.contains_key(&arm)
                    && self.declared_owner(arm).is_none()
                    // A product assembled from field demands alone is
                    // not evidence that an open input supplies a record.
                    && self.closed_product(arm)
                    && self.record_kind(arm) == Some(true)
            })
            // Unequal record widths already have a valid ordinary
            // join. Leave that path unchanged; only a common closed
            // field layout needs this earlier conversion.
            && self.products.get(&arms[0])?.keys().eq(self.products.get(&arms[1])?.keys()))
        .then_some(arms)
    }

    // §3.3. The same independent producer witness decides that a
    // direct record conditional supplies, rather than omits, a
    // replayable record parameter. Do not wait for an omission probe
    // that would have to close the unconverted branch.
    pub(in super::super) fn direct_record_argument(&self, value: Id, input: Id) -> bool {
        self.direct_record_input(value, input).is_some()
    }

    fn direct_record_input(&self, value: Id, target: Id) -> Option<(Id, [Id; 2], Product<Id>)> {
        let casts = self.casts.as_ref()?;
        let row = self.written(target);
        if row == target
            || !self.field_reads.contains_key(&row)
            || casts.read_rows.get(&target) != Some(&Some(row))
            || casts.read_modules.contains_key(&row)
            || self.writable_record_read(target, row)
            || self.ports[target].top
            || self.ports[target].top_skeleton
            || self.ports[row].top
            || self.ports[row].top_skeleton
            || self.optional.get(&row).is_some_and(|keys| !keys.is_empty())
        {
            return None;
        }
        let fields = self.fields(row)?;
        if fields.is_empty()
            || !fields.iter().all(|(key, &field)| {
                matches!(key, Field::Name(_))
                    && self
                        .expected_name(field)
                        .and_then(Base::from_name)
                        .is_some()
            })
        {
            return None;
        }
        Some((row, self.direct_record_arms(value)?, fields))
    }

    fn direct_record_boundary(&mut self, value: Id, target: Id) -> Option<Id> {
        let (row, mut arms, fields) = self.direct_record_input(value, target)?;
        // The ordinary receiver resolver can consume the converted
        // source later, but the branch's raw fields must never meet
        // this expected row. Apply the same boundary to each arm.
        let returned = self.casts.as_ref()?.read_results.contains_key(&row);
        for arm in &mut arms {
            let checked = self.enter_fields(*arm, row, fields.clone());
            self.flow(checked, row);
            if returned {
                // An argument returned as a value retains the common
                // width of the converted records, not the raw join.
                let view = self.port();
                self.spread(view, *arm, fields.clone());
                *arm = view;
            } else {
                *arm = checked;
            }
        }
        Some(self.join_branch_values(arms[0], arms[1]))
    }

    fn enter(&mut self, value: Id, target: Id) -> Id {
        if let Some(checked) = self.direct_record_boundary(value, target) {
            return checked;
        }
        if self.record_call(target, None) {
            return value;
        }
        self.settle(value);
        if let Some(to) = self.ground_name(target, true) {
            let casts = self.casts.as_ref().unwrap();
            if !casts.rules.enters(casts.module, to) {
                return value;
            }
            let Some(from) = self
                .ground_name(value, false)
                .filter(|_| !self.joined(value))
            else {
                self.delay(value, target, Side::Result);
                return target;
            };
            return if let Some(domain) = self.direct_cast(value, from, to) {
                self.check_domain(value, domain);
                target
            } else {
                value
            };
        }
        if self.applied_target(target).is_some() {
            self.delay(value, target, Side::Result);
            return target;
        }
        if !self.convertible(target, DEPTH) {
            return value;
        }
        if let Some(a) = self.ports[target].arrow {
            let known = self.ports[value].arrow.map(|a| a.input);
            let input = self.leave(a.input, known);
            let output = self.port();
            let domain = self.arrow(input, output, a.latent);
            self.flow(value, domain);
            let checked = self.enter(output, a.output);
            self.flow(checked, a.output);
            return self.arrow(a.input, a.output, a.latent);
        }
        let Some(fields) = self.fields(target) else {
            return value;
        };
        self.enter_fields(value, target, fields)
    }

    fn enter_fields(&mut self, value: Id, target: Id, fields: Product<Id>) -> Id {
        // Demanding the parts of the join would equate its branches first.
        if let Some(&[left, right]) = self.casts.as_ref().unwrap().branches.get(&value) {
            let left = self.enter(left, target);
            self.flow(left, target);
            return self.enter(right, target);
        }
        let parts = fields.keys().map(|k| (k.clone(), self.port())).collect();
        let domain = self.product_like(target, &parts, false);
        if self.leaf(value) && self.products.contains_key(&domain) {
            self.casts.as_mut().unwrap().product_inputs.insert(value);
        }
        self.flow(value, domain);
        for (key, &to) in &fields {
            let checked = self.enter(parts[key], to);
            self.flow(checked, to);
        }
        self.product_like(target, &fields, true)
    }

    // The domain to demand from a supplied function. Its known input is
    // a type, not another incoming value, so nothing flows from it.
    fn leave(&mut self, target: Id, known: Option<Id>) -> Id {
        if !self.convertible(target, DEPTH) {
            return target;
        }
        if self.expected_name(target).is_some() {
            let Some(known) = known else {
                let input = self.port();
                self.delay(input, target, Side::Input);
                return input;
            };
            return self.supplied(target, known, None).unwrap_or(target);
        }
        if let Some(a) = self.ports[target].arrow {
            let known = known.and_then(|id| self.ports[id].arrow);
            let input = self.port();
            let checked = self.enter(input, a.input);
            self.flow(checked, a.input);
            let output = self.leave(a.output, known.map(|a| a.output));
            return self.arrow(input, output, a.latent);
        }
        let Some(fields) = self.fields(target) else {
            return target;
        };
        let known = known.and_then(|id| self.fields(id));
        let parts = fields
            .iter()
            .map(|(k, &x)| {
                let known = known.as_ref().and_then(|xs| xs.get(k).copied());
                (k.clone(), self.leave(x, known))
            })
            .collect();
        self.product_like(target, &parts, true)
    }

    fn product_like(&mut self, target: Id, fields: &Product<Id>, provided: bool) -> Id {
        if let Some((head, _)) = self.variants.get(&target)
            && matches!(head.owner, Nominal::Enum(_))
        {
            let head = head.clone();
            return self.variant(head, fields[&Field::Index(0)], provided);
        }
        let id = self.port();
        self.product(id, fields.clone(), provided);
        if let Some(optional) = self.optional.get(&self.written(target)).cloned() {
            self.optional.insert(id, optional);
        }
        match self.variants.get(&target) {
            Some((head, _)) => {
                let head = head.clone();
                self.variant(head, id, provided)
            }
            None => id,
        }
    }

    // A type written by the domain of a function, as a fresh source.
    fn supplied(&mut self, from: Id, to: Id, evidence: Option<&Self>) -> Option<Id> {
        let known = evidence.unwrap_or(self);
        let name = known.ground_name(to, true)?;
        let from = self.expected_name(from)?;
        if !self.rule(from, name) {
            return None;
        }
        let head = known
            .variants
            .get(&known.written(to))
            .map(|(head, _)| head.clone());
        Some(match (Base::from_name(name), head) {
            (Some(atom), _) => {
                let id = self.port();
                self.supply(id, Bound::scalar(atom));
                id
            }
            (None, Some(head)) => {
                let args = self.port();
                self.product(args, Product::new(), true);
                self.variant(head, args, true)
            }
            (None, None) => return None,
        })
    }

    fn delay(&mut self, value: Id, target: Id, side: Side) {
        let casts = self.casts.as_mut().unwrap();
        casts.pending.push(Pending {
            module: casts.module,
            value,
            target,
            side,
        });
    }

    fn rule(&self, from: &str, to: &str) -> bool {
        self.rule_in(self.module(), from, to)
    }

    fn rule_in(&self, module: Module, from: &str, to: &str) -> bool {
        let scalar = Base::from_name(from);
        !(from == to
            || scalar
                .zip(Base::from_name(to))
                .is_some_and(|(x, y)| x.below(y))
            || !self
                .casts
                .as_ref()
                .is_some_and(|c| c.rules.connects(module, from, to)))
    }

    fn direct_cast(&self, value: Id, from: &str, to: &str) -> Option<Domain> {
        if !self.rule(from, to) {
            return None;
        }
        Some(match Base::from_name(from) {
            Some(atom) => Domain::Scalar(atom),
            None => Domain::Struct(self.variants.get(&value)?.0.clone()),
        })
    }

    fn check_domain(&mut self, value: Id, domain: Domain) {
        match domain {
            Domain::Scalar(atom) => self.require(value, Bound::scalar(atom)),
            Domain::Struct(head) => {
                let args = self.port();
                self.product(args, Product::new(), false);
                let domain = self.variant(head, args, false);
                self.flow(value, domain);
            }
        }
    }

    // Solve the producers independently of their consuming boundaries.
    // A single snapshot serves all delayed sites, including nested calls.
    pub(super) fn resolve_casts(&mut self) -> bool {
        // A tentative solve can precede final construction planning.
        self.original_elements();
        if !self.casts.as_ref().unwrap().pending.is_empty() && self.has_nominal_heads() {
            self.expose_callback_arguments();
            self.separate_product_inputs();
        }
        // A rule can target a product as a whole. When it cannot fire,
        // its covariant components still have smaller written expectations.
        while !self.casts.as_ref().unwrap().pending.is_empty() {
            let pending = std::mem::take(&mut self.casts.as_mut().unwrap().pending);
            if !self.resolve_boundaries(pending) {
                return false;
            }
        }
        true
    }

    fn resolve_boundaries(&mut self, pending: Vec<Pending>) -> bool {
        let mut evidence = self.snapshot();
        if evidence.solve_constraints(None) != Some(true) {
            for p in pending {
                self.connect(p);
            }
            return true;
        }
        let open = evidence.open_sources();
        let outer = self.casts.as_ref().unwrap().module;
        let mut compatible = true;
        for p in pending {
            let Pending {
                module,
                value,
                target,
                side,
            } = p;
            for g in [&mut *self, &mut evidence] {
                g.casts.as_mut().unwrap().module = module;
            }
            match side {
                Side::Input => {
                    if let Some(input) = self.supplied(target, value, Some(&evidence)) {
                        self.flow(input, value);
                        continue;
                    }
                }
                // Every member has its own conversion or is already in the
                // target. The runtime tag selects one of them.
                Side::Result | Side::Operand(_)
                    if !evidence.has_open_source(value, &open)
                        && let Some(refused) = evidence.each_member(value, target, self) =>
                {
                    for &from in &refused {
                        self.flow(from, target);
                    }
                    continue;
                }
                Side::Result | Side::Operand(_) => {
                    // The producer graph has no edges from the consumer.
                    // Never instantiate a rule with an open formal, even if
                    // the expectation would close the missing parameter.
                    if let Some(to) = self.applied_target(target) {
                        match evidence.applied_boundary(value, &open, &to) {
                            Applied::Converted => continue,
                            Applied::Disjoint => compatible = false,
                            Applied::Structural => {}
                        }
                        if let Some(fields) = self.fields(target) {
                            let checked = self.enter_fields(value, target, fields);
                            self.flow(checked, target);
                            continue;
                        }
                    }
                    if let (Some(from), Some(to)) = (
                        evidence.ground_name(value, false),
                        self.ground_name(target, true),
                    ) && let Some(domain) = evidence.direct_cast(value, from, to)
                        && !evidence.has_open_source(value, &open)
                    {
                        self.check_domain(value, domain);
                        continue;
                    }
                }
            }
            self.connect(p);
        }
        self.casts.as_mut().unwrap().module = outer;
        compatible
    }

    // Preserve ordinary checking for identical heads, including every
    // covariant field. A failed conversion between two different closed
    // heads cannot be repaired by subsequent shape decomposition.
    fn applied_boundary(&self, value: Id, open: &HashSet<Id>, to: &kinds::Term) -> Applied {
        use kinds::{Constructor::Scalar, Head::Known};
        let Some(sources) = self.cast_sources(value, open) else {
            return Applied::Structural;
        };
        let casts = self.casts.as_ref().unwrap();
        let mut converted = false;
        let mut structural = false;
        // As in each_member, multiple scalar alternatives have no tag.
        let tagged = sources
            .iter()
            .filter(|t| matches!(t.head, Known(Scalar(_))))
            .count()
            <= 1;
        for from in &sources {
            if from == to
                || matches!((&from.head, &to.head),
                (Known(Scalar(a)), Known(Scalar(b))) if a.below(*b))
            {
                continue;
            }
            if (tagged || !matches!(from.head, Known(Scalar(_))))
                && casts.rules.path(casts.module, from, to).is_some()
            {
                converted = true;
            } else if from.head == to.head {
                structural = true;
            } else {
                return Applied::Disjoint;
            }
        }
        if converted && !structural {
            Applied::Converted
        } else {
            Applied::Structural
        }
    }

    // A scalar lower bound can represent only part of a union. Include
    // nominal arrivals before concluding anything about an applied rule.
    fn cast_sources(&self, value: Id, open: &HashSet<Id>) -> Option<HashSet<kinds::Term>> {
        let mut seen = HashSet::from([value]);
        let mut work = vec![value];
        let mut sources = HashSet::new();
        while let Some(id) = work.pop() {
            if open.contains(&id) {
                return None;
            }
            let lower = self.ports[id].lower;
            if lower.range {
                return None;
            }
            if lower.unit {
                sources.insert(kinds::Term::known(kinds::Constructor::Unit));
            }
            for atom in lower.scalars.atoms() {
                sources.insert(kinds::Term::known(kinds::Constructor::Scalar(atom)));
            }
            if !self.leaf(id) {
                sources.insert(self.cast_term(id, Some(open))?);
            }
            work.extend(self.arrivals(id).filter(|&from| seen.insert(from)));
        }
        Some(sources)
    }

    /// Quotients, whose type follows from the numerator at the end.
    pub(in super::super) fn quotients(&self) -> impl Iterator<Item = Id> {
        self.operators
            .iter()
            .filter(|(carrier, out, _)| carrier != out)
            .map(|&(_, out, _)| out)
    }

    // Ports whose lower bound a later use can still extend.
    pub(in super::super) fn open_sources(&self) -> HashSet<Id> {
        let mut open = HashSet::new();
        self.mark_interface(
            self.members.iter().chain(&self.projections).copied(),
            |i, pos| {
                if !pos && !self.ports[i].annotated && self.leaf(i) {
                    open.insert(i);
                }
            },
        );
        open.extend(self.operators.iter().map(|&(_, out, _)| out));
        open.extend(self.elements.iter().map(|&(_, _, out)| out));
        open.extend(self.rigid.iter().map(|&(id, _)| id));
        open
    }

    // An alternative is not an ordinary edge until the defaults settle.
    fn joined(&self, value: Id) -> bool {
        self.product_bounds.contains_key(&value)
            || self
                .defaults
                .iter()
                .any(|d| alternative(d) && d.to == value)
    }

    // §6.5. Treat the members of a union on their own and return those the
    // target refuses. None for a single source, which keeps the check of
    // its whole domain, and for a union no rule applies to.
    fn each_member(&self, value: Id, target: Id, targets: &Self) -> Option<Vec<Id>> {
        let to = targets.ground_name(target, true)?;
        let members = self.members(value)?;
        if members.len() < 2 || !members.keys().any(|from| self.rule(from, to)) {
            return None;
        }
        let included = |from: &str| {
            from == to
                || Base::from_name(from)
                    .zip(Base::from_name(to))
                    .is_some_and(|(x, y)| x.below(y))
        };
        // Scalars share one register without a tag, so two of them cannot
        // select different conversions.
        let scalar = |from: &str| Base::from_name(from).is_some();
        let tagged = members.keys().filter(|from| scalar(from)).count() < 2;
        members
            .iter()
            .filter(|&(from, _)| {
                !included(from) && !(self.rule(from, to) && (tagged || !scalar(from)))
            })
            // A source found only by the evidence has no port to report.
            .map(|(_, &id)| (id < targets.ports.len()).then_some(id))
            .collect()
    }

    // The name of every source and a port that supplies it. None when one of them has no name.
    fn members(&self, value: Id) -> Option<BTreeMap<&str, Id>> {
        let mut names = BTreeMap::new();
        let mut seen = HashSet::from([value]);
        let mut work = vec![value];
        while let Some(id) = work.pop() {
            let lower = self.ports[id].lower;
            for atom in lower.scalars.atoms() {
                names.entry(atom.name()).or_insert(id);
            }
            if lower.unit || lower.range {
                return None;
            }
            if !self.leaf(id) {
                names.entry(self.ground_name(id, false)?).or_insert(id);
            }
            work.extend(self.arrivals(id).filter(|&from| seen.insert(from)));
        }
        Some(names)
    }

    // The ports that flow into `id`, with the alternatives of a branch.
    fn arrivals(&self, id: Id) -> impl Iterator<Item = Id> {
        let bounds = self.product_bounds.get(&id).into_iter().flatten();
        let defaults = self
            .defaults
            .iter()
            .filter(move |d| alternative(d) && d.to == id)
            .map(|d| &d.from);
        self.ports[id]
            .before
            .iter()
            .chain(bounds)
            .chain(defaults)
            .copied()
    }

    fn connect(&mut self, p: Pending) {
        match p.side {
            Side::Result => self.flow(p.value, p.target),
            Side::Input => self.flow(p.target, p.value),
            Side::Operand(ordinary) => self.flow(p.value, ordinary),
        }
    }

    pub(in super::super) fn has_open_source(&self, value: Id, open: &HashSet<Id>) -> bool {
        if open.is_empty() {
            return false;
        }
        let mut seen = HashSet::from([value]);
        let mut work = vec![value];
        while let Some(id) = work.pop() {
            if open.contains(&id) {
                return true;
            }
            work.extend(self.arrivals(id).filter(|&from| seen.insert(from)));
        }
        false
    }
}

fn alternative(link: &defaults::Choice<Id>) -> bool {
    !link.thunk && link.missing.is_none()
}

// §6.5. A finite nominal argument converts in one step. Recursive and
// collection arguments keep one invariant center instead.
pub(super) fn covariant(head: &Head) -> bool {
    head.layout.as_ref().is_some_and(|layout| {
        !layout.recursive
            && !layout.arrows
            && (0..layout.arity).all(|i| {
                !layout.invariant_parameter(i) && !layout.stores_input(i) && !layout.in_list(i)
            })
    })
}
