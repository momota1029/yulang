//! Build simultaneous value and row constraints. Reading a computation
//! parameter contributes its row at the use site, inside any consumer.
use super::super::super::{
    branch::condition::{self, Group},
    operators::Infix,
};
use super::*;
use graph::MethodPlan;
#[cfg(test)]
use graph::source_probe::events;
mod calls;
mod cells;
mod clauses;
mod conditions;
mod data_fields;
mod enums;
mod equality;
mod errors;
mod field_rows;
mod flow;
mod handler;
mod immediate_rows;
mod local;
mod members;
mod methods;
mod result_calls;
#[cfg(test)]
mod returned_views;
mod symbolic;
mod symbols;
pub(super) use result_calls::{ResultCall, ResultRequirement};
mod recollect;
mod recursive_columns;
mod rules;
pub(super) use members::Selection;
mod packets;
mod products;
pub(super) use products::opaque;
mod quote;
pub(super) use quote::BlockDraw;
#[cfg(test)]
mod state;
use super::super::product as syntax;
pub(in super::super) use handler::{Arm, Clause, Handler, Queue};
pub(super) use handler::{ListCase, Reentry};

#[derive(Clone, Copy)]
pub(super) struct ConstructionUses<'a> {
    pub position: usize,
    bindings: &'a LexicalPorts,
    // A method may introduce the result list itself. Keep the
    // initializer's pending selections in the disposable solve.
    dots: &'a [handler::Dot],
}

impl ConstructionUses<'_> {
    pub fn pending(&self) -> bool {
        !self.dots.is_empty()
    }
}

impl Driver<'_> {
    // An open function may build heterogeneous rows before a caller
    // supplies the closed list annotation. Recover only the declared
    // layout here. The application still checks every value and field.
    pub(in super::super) fn annotated_item_position(&self, ty: &Node) -> Option<AnyPosition> {
        let mut g = Graph::with_outputs(&self.attached, &self.effects.catalog);
        let id = g.port();
        annotate_value(self, &mut g, id, ty, false)?;
        g.solve_item_position(id)
    }

    pub(in super::super) fn stored_item_position(&self, ty: &Node) -> Option<AnyPosition> {
        if !self.contains_stored_argument(ty) {
            return None;
        }
        let mut g = Graph::with_outputs(&self.attached, &self.effects.catalog);
        let id = g.port();
        annotate_value(self, &mut g, id, ty, false)?;
        g.solve()?.then_some(())?;
        if g.stored_leaf(id) || g.stored_paths(std::iter::once(id)).contains(&id) {
            g.stored_position(id)
        } else {
            None
        }
    }

    // Check the declared arrow without evaluating its body. The field
    // keeps the function and its latent row, so loading the record does
    // not move the operation outside the eventual caller's delimiter.
    pub(in super::super) fn check_function_field(
        &self,
        scheme: &Scheme,
        cb: Callback,
        ty: &Node,
        site: &Node,
    ) -> Check<()> {
        let mut graph = Graph::with_outputs(&self.attached, &self.effects.catalog);
        let callee = scheme.instantiate(&mut graph);
        let input = cb
            .input
            .and_then(|t| products::endpoint(self, &mut graph, t, true))
            .ok_or_else(|| unsupported(ty))?;
        let row = graph.row();
        let result = graph.call(callee, input, None, row);
        if let Some(output) = cb.output {
            let demand = products::endpoint(self, &mut graph, output, false)
                .ok_or_else(|| unsupported(ty))?;
            graph.flow(result, demand);
        }
        if !graph.solve().ok_or_else(|| unsupported(ty))? {
            return Err(mismatch(site));
        }
        if !matches!(cb.grant.permission, Permission::Hidden)
            && graph
                .known(row, &self.effects.catalog)
                .iter()
                .any(|&parent| !cb.grant.permission.allows(parent))
        {
            return Err(mismatch(site));
        }
        Ok(())
    }

    // Closed expressions and value initializers have no SCC. Fix
    // pattern requirements, argument positions and selection against
    // the inferred types before specializing a particular invocation.
    pub(in super::super) fn check_root(
        &mut self,
        item: &Node,
        position: Option<usize>,
    ) -> Check<()> {
        let root = match item.kind() {
            K::OperatorChain | K::PostfixIfExpression | K::Manuscript => item.clone(),
            // A loop body needs the same invariant write checks and
            // list construction plans at top level as in a block.
            K::ForStatement => item.clone(),
            K::BindingStatement => {
                let Some(body) = item.last_child().and_then(|n| n.first_child()) else {
                    return Ok(());
                };
                body
            }
            _ => return Ok(()),
        };
        let prefix = self.value_prefix(item, position, &root);
        if let Some(key) = &prefix
            && self.reuse_prefix(item, key)
        {
            return Ok(());
        }
        self.check_expression(item, position, root, None, prefix)
    }

    pub(in super::super) fn check_cast(
        &mut self,
        item: &Node,
        rule: &casts::Rule,
        input: &Node,
        output: &Node,
    ) -> Check<()> {
        let signature = (rule, input, output);
        let body = rule.body.clone();
        self.check_expression(item, rule.position, body, Some(signature), None)
    }

    fn check_expression(
        &mut self,
        item: &Node,
        position: Option<usize>,
        root: Node,
        cast: Option<(&casts::Rule, &Node, &Node)>,
        mut prefix: Option<stored::Prefix>,
    ) -> Check<()> {
        // A root can select a method before specialization reaches
        // Driver::receiver. Never publish the provisional graph or
        // treat a pending body as a failed lookup.
        loop {
            let mut requests = Vec::new();
            self.check_expression_once(item, position, &root, cast, &mut prefix, &mut requests)?;
            if requests.is_empty() {
                return Ok(());
            }
            self.solve_requested(requests)?;
        }
    }

    fn check_expression_once(
        &mut self,
        item: &Node,
        position: Option<usize>,
        root: &Node,
        cast: Option<(&casts::Rule, &Node, &Node)>,
        prefix: &mut Option<stored::Prefix>,
        requests: &mut Vec<Rc<Definition>>,
    ) -> Check<()> {
        let mut g = Graph::with_casts(self, item);
        let now = g.row();
        let mut params = LexicalPorts::new();
        let mut demand = None;
        if let Some((rule, input, output)) = cast {
            let mut vars = HashMap::new();
            let boundary = g.port();
            let arg = g
                .term_port(self, &rule.pattern.source, &mut vars, true, Some(boundary))
                .ok_or_else(|| unsupported(input))?;
            let result = g
                .term_port(self, &rule.pattern.target, &mut vars, false, Some(boundary))
                .ok_or_else(|| unsupported(output))?;
            params.insert(&rule.param, arg);
            demand = Some(result);
        }
        let mut schedule = Schedule {
            discover: (!self.sleeping.is_empty()).then(Vec::new),
            ..Schedule::default()
        };
        let locals = HashMap::new();
        let mut dots = Vec::new();
        let mut source = Source {
            marker: None,
            d: self,
            position,
            params: &params,
            locals: &locals,
            g: &mut g,
            dots: &mut dots,
            in_arm: false,
            owner: 0,
            schedule: &mut schedule,
        };
        let mut bindings = LexicalPorts::new();
        let output = if item.kind() == K::BindingStatement {
            let pattern = item.first_child().and_then(|h| h.first_child());
            source.initializer(pattern.as_ref(), root, now).map(|id| {
                let id = source.g.alias(id);
                if let Some(pattern) = pattern {
                    source.declaration_ports(&pattern, id, now, &mut bindings);
                    // Publish the written arrow, not the original
                    // initializer's pre-ascription scheme.
                    if let Some(ty) = bindings::named_value_annotation(&pattern)
                        && source.g.binding_arrows.iter().any(|(site, _)| site == &ty)
                        && let Some(&declared) = bindings.values().next()
                    {
                        return declared;
                    }
                    source.declared_values(item, &pattern, &bindings);
                }
                id
            })
        } else {
            source.expr(root, now)
        };
        if schedule.waiting && schedule.collect_methods(&mut self.sleeping, requests) {
            return Ok(());
        }
        if output.is_none() && schedule.waiting && self.selections.is_some() && cast.is_none() {
            self.probe_members(root, position);
        }
        let result = match output {
            Some(id) => id,
            None if cast.is_some() => {
                return Err(schedule
                    .invalid
                    .or(schedule.missing)
                    .unwrap_or_else(|| unsupported(root)));
            }
            None if schedule.waiting && !g.shared.is_empty() => g.port(),
            None => {
                return match schedule.invalid.or(schedule.missing) {
                    Some(err) => Err(err),
                    _ => Ok(()),
                };
            }
        };
        if let Some(target) = demand {
            g.flow(result, target);
        }
        if item.kind() == K::BindingStatement {
            g.initializer = output;
        }
        if item.kind() == K::BindingStatement && (!bindings.is_empty() || g.inferred_cell.is_some())
        {
            g.plan_constructions(
                self,
                position.map(|position| ConstructionUses {
                    position,
                    bindings: &bindings,
                    dots: &dots,
                }),
            );
        }
        let valid = if self.sleeping.is_empty() {
            handler::resolve(self, &locals, &mut g, dots, &mut schedule)
        } else {
            handler::resolve_entry(self, &locals, &mut g, dots, &mut schedule)
        };
        if schedule.collect_methods(&mut self.sleeping, requests) {
            return Ok(());
        }
        if let Some(err) = schedule.invalid {
            return Err(err);
        }
        // Explicit premises may have no method call in the body.
        // The emitter would then have no site at which to report a
        // missing dictionary.
        let explicit = g
            .elements
            .iter()
            .any(|(_, k, _)| k.as_ref().is_some_and(|k| k.explicit));
        if let Some(issue) = g
            .selection_error
            .take_if(|e| explicit || matches!(e, SelectionError::Unary(..)))
        {
            return Err(self.locate(root, issue.diagnostic(root)));
        }
        if cast.is_some() {
            if valid.is_none() {
                return Err(unsupported(root));
            }
            if !g.visible(now).is_empty() || g.selection_error.is_some() || !g.covered(now, &[]) {
                return Err(mismatch(root));
            }
        }
        // A closed call reports the tuple arity at the use site.
        // Unsatisfiable declaration bodies keep their SCC diagnostic.
        if valid == Some(false)
            && let Some(conflict) = g.product_error.take()
        {
            return Err(self.locate(root, g.explain(self, conflict.diagnostic(self, root))));
        }
        if valid == Some(false)
            && (!g.shared.is_empty() || g.has_script_family(self.lib.exports.acts.len()))
        {
            return Err(self.locate(root, g.explain(self, stored::inconsistent(root))));
        }
        if valid == Some(false) {
            let issue = g.explain(self, mismatch(root));
            return Err(self.locate(root, g.narrow_reference_operator(root, issue)));
        }
        if valid == Some(true) {
            g.close_uses();
            g.check_binding_arrow_rows(self)?;
            g.finish_result_initializer(self, position, root, &bindings)?;
            g.share_cell(root, &mut self.stored, &mut self.weak);
            g.mark_weak_projections();
            // §6.3. A closed expression has no caller to supply an
            // unresolved Eq premise. Weak captures are reopened with
            // the rest of the module, and arrows retain their demands.
            if g.shared.is_empty()
                && g.projections.is_empty()
                && g.members.is_empty()
                && g.operators.iter().any(|&(_, _, op)| op == Arithmetic::Eq)
            {
                return Err(self.locate(root, error(root, Cause::Ambiguous("Eq".into()))));
            }
            let mut retained = false;
            let mut arrow_names = Vec::new();
            if let Some(at) = position.and_then(|i| self.link.map(|l| l.at(i))) {
                // Each projection uses IDs from the same initializer
                // graph. Pair each ID with one initializer key, not
                // one key per binder. Previously captured positions
                // are installed by Captures::open before this key is used.
                let weak = (item.kind() == K::BindingStatement
                    && !bindings.is_empty()
                    && g.product_has_callable_field(result)
                    && !self.initializer_is_value(&Env::at(position), root))
                .then(|| self.weak.shared_center());
                let mut split = weak
                    .is_none()
                    .then(|| g.split_bindings(&bindings))
                    .flatten();
                for (name, &port) in bindings.iter() {
                    if g.is_arrow(port) && port == result {
                        arrow_names.push(at.binding_key(name));
                        continue;
                    }
                    g.share_binding(port, &mut self.weak);
                    let view = split.as_mut().and_then(|parts| parts.remove(&port));
                    if let Some(mut s) =
                        self.stored
                            .project(&mut g, port, item, root, Some(name), view)
                    {
                        s.stored = weak;
                        let s = Arc::new(s);
                        self.stored.note(&s);
                        self.stored.values.insert(at.binding_key(name), s);
                        retained = true;
                    }
                }
            }
            if (!retained || !arrow_names.is_empty())
                && (!g.shared.is_empty()
                    || (item.kind() == K::BindingStatement && g.is_arrow(result)))
                && let Some(scheme) = self.stored.project(&mut g, result, item, root, None, None)
            {
                self.stored.initializer(item, arrow_names, scheme);
                if let Some(key) = prefix.take() {
                    // A curried argument is only a candidate until solving.
                    // Only actual site-specific plans prevent prefix reuse.
                    g.resolve_column_plans(self);
                    self.stored.remember_prefix(item, key, &g);
                }
            }
            if output.is_some() {
                self.publish_plans(&mut g);
            }
        }
        Ok(())
    }

    // The build tool needs exactly the writes of this component. All
    // reads in the solver use the original driver. Publication itself
    // consumes the solved graph, with only float evidence merged by AND.
    #[cfg(not(target_family = "wasm"))]
    fn record_plans(&mut self, g: &mut Graph) -> Decisions {
        let mut earlier = std::mem::take(&mut self.decisions);
        self.publish_plans(g);
        let changes = std::mem::take(&mut self.decisions);
        earlier.copy_sites(&changes, |_| true);
        self.decisions = earlier;
        changes
    }

    // Publish decisions only for a solved graph. Probes of optional
    // arguments or method candidates must not alter evaluation order.
    fn publish_plans(&mut self, g: &mut Graph) {
        g.publish_constructions(&mut self.decisions);
        g.publish_sequence_cells(&mut self.arrays);
        self.uses.extend(g.uses());
        self.publish_results(g);
        self.decisions
            .representations
            .extend(g.take_representations());
        super::graph::merge_float_cells(&mut self.decisions.float_cells, g.float_cells.drain());
        g.resolve_column_plans(self);
        self.decisions.column_plans.extend(g.column_plans.drain(..));
        self.decisions
            .representation_calls
            .extend(g.inner_calls.drain(..));
        self.decisions
            .fixed_roles
            .extend(g.inner_fixed_roles.drain(..));
        self.decisions.lambdas.extend(g.lambda_slots.drain(..));
        self.decisions.numbers.extend(g.local_numbers.drain(..));
        #[cfg(test)]
        self.prerequisite_reports
            .extend(g.prerequisite_reports.drain(..));
        self.decisions.field_checks.extend(g.field_checks.drain(..));
        self.decisions.enum_lists.extend(g.enum_lists.drain(..));
        self.decisions.top_lists.extend(g.take_top_lists());
        self.decisions.top_cells.extend(g.top_cells.drain(..));
        self.decisions
            .reference_checks
            .extend(g.reference_checks.drain(..));
        self.decisions
            .binding_arrows
            .extend(g.binding_arrows.drain(..).map(|(ty, _)| ty));
        self.decisions.local_groups.extend(g.local_groups.drain(..));
        self.decisions.call_plans.extend(g.plans.drain(..));
        for (site, method) in g.methods.drain(..) {
            let selection = match method {
                MethodPlan::Effect(op) => {
                    self.decisions.method_plans.insert(site, op);
                    continue;
                }
                MethodPlan::ReadReference => cps::Selection::ReadReference,
                MethodPlan::RunReference => cps::Selection::RunReference,
            };
            if let Some(c) = &mut self.cps {
                c.select(&site, selection);
            }
        }
        self.decisions
            .display_plans
            .extend(g.display_sites.drain(..));
        self.decisions
            .operand_plans
            .extend(g.operand_sites.drain(..));
        self.decisions
            .callback_inputs
            .extend(g.callback_inputs.drain(..));
        self.decisions
            .receiver_plans
            .extend(g.receiver_sites.drain(..));
        // Only explicit suffixes consult this table. Quotation calls
        // already name their dictionaries. They still participate in
        // method analysis on the graph before plans are published.
        self.decisions
            .keyed_plans
            .extend(g.keyed_sites.drain(..).filter(|n| {
                !matches!(
                    n.kind(),
                    K::YmInlineRef | K::InlineDocumentExpression | K::BlockDocumentExpression
                )
            }));
        self.decisions
            .buffered_plans
            .extend(g.settled_buffers.drain(..));
        self.decisions.buffered_plans.extend(
            g.buffered
                .drain(..)
                .map(|(site, formal)| (site, g.computations.contains_key(&formal))),
        );
    }
}

pub(super) fn component(
    d: &mut Driver<'_>,
    fs: &[&Definition],
    schedule: &mut Schedule,
    buffers: &mut graph::Buffers,
) -> Option<Check<Vec<Scheme>>> {
    buffers.use_for(Graph::with_casts(d, &fs[0].body), |graph| {
        match recollect::collect(d, fs, schedule, graph)? {
            Err(e) => Some(Err(e)),
            Ok(Component::Exported(schemes)) => {
                if schedule.preview.is_none() {
                    if schedule.transferring && !graph.can_record(d) {
                        schedule.transferring = false;
                    }
                    #[cfg(not(target_family = "wasm"))]
                    if schedule
                        .delayed
                        .as_ref()
                        .is_some_and(|pass| pass.recording())
                        && schedule.independent()
                        && schemes.iter().all(Scheme::closed_header)
                        && graph.can_record(d)
                    {
                        let plans = d.record_plans(graph);
                        schedule.delayed.as_mut().unwrap().published(plans);
                        return Some(Ok(schemes));
                    }
                    d.publish_plans(graph);
                }
                Some(Ok(schemes))
            }
            Ok(Component::LocalLayouts) => {
                // A checked body may require a dictionary relation the
                // scheme cannot export. Its local column layouts remain
                // valid for direct lowering. Keep the scheme unavailable.
                if schedule.preview.is_none() {
                    graph.resolve_column_plans(d);
                    d.decisions
                        .column_plans
                        .extend(graph.column_plans.drain(..));
                }
                None
            }
        }
    })
}

impl Graph {
    fn check_binding_arrow_rows(&mut self, d: &Driver<'_>) -> Check<()> {
        for (row, site, allowed) in std::mem::take(&mut self.binding_arrow_rows) {
            if self
                .known(row, &d.effects.catalog)
                .iter()
                .any(|&p| !allowed.allows(p))
            {
                return Err(d.locate(&site, mismatch(&site)));
            }
            self.defer_limit(d, row, &site, allowed);
        }
        Ok(())
    }
}

enum Component {
    Exported(Vec<Scheme>),
    LocalLayouts,
}

// A nested component has the same header, constraint and projection
// phases. Only the names in scope and the destination of its plans vary.
fn solve_component(
    d: &Driver<'_>,
    fs: &[&Definition],
    schedule: &mut Schedule,
    g: &mut Graph,
    lexical: Option<&local::Scope>,
    trial: &mut recollect::Trial,
) -> Option<Check<Component>> {
    if lexical.is_none()
        && let [f] = fs
        && let Some(scheme) = symbolic::direct(d, f, schedule, g)
    {
        return Some(Ok(Component::Exported(vec![scheme])));
    }
    let mut locals = HashMap::new();
    let mut bodies = Vec::with_capacity(fs.len());
    let mut checks = Vec::new();
    for &f in fs {
        let mut params = LexicalPorts::new();
        let mut defaults = Vec::new();
        let now = g.row();
        if let Some(row) = f.result.as_ref().and_then(annotation) {
            let permission = if effects::Catalog::row_parameter(&row) {
                Permission::Hidden
            } else {
                match d.effects.catalog.permission(&row) {
                    Ok(p) => p,
                    Err(e) if matches!(e.cause, Cause::Unsupported(_)) => return None,
                    Err(e) => return Some(Err(e)),
                }
            };
            let lifts = d.effects.catalog.error_lifts(&permission);
            checks.push((now, row, permission, lifts));
        }
        // T3 observes the body before protected input effects are
        // released to the caller. In a cycle these can differ.
        let returned = if let Some((_, _, _, lifts)) = checks.last().filter(|(id, ..)| *id == now) {
            let r = g.row();
            let catalog = &d.effects.catalog;
            g.convert(
                now,
                r,
                lifts
                    .iter()
                    .map(|&(source, via)| (catalog.error_op(source), catalog.error_op(via))),
            );
            r
        } else {
            now
        };
        let signature = match &f.scheme {
            Some(scheme) => Some(scheme.clone()),
            None if !f.clauses.is_empty() => None,
            None => match poly::Scheme::with_actions(f, d.types_at(&f.body)) {
                Ok(sig) => sig.map(Rc::new),
                Err(e) => return Some(Err(e)),
            },
        };
        let higher = graph::constructors::Header::read(d, f);
        let (root, result) = if let Some(pair) = higher
            .as_ref()
            .and_then(|h| g.declare_higher(d, h, f, &mut params, returned))
        {
            pair
        } else if let Some(scheme) = signature {
            match g.declare_signature(&scheme, &mut params, returned, d) {
                Ok(pair) => pair,
                Err(e) => return Some(Err(e)),
            }
        } else {
            let signature = g.value_binders(d, f);
            let signed = signature.is_some();
            let mut variables = signature.unwrap_or_default();
            let mut args = smallvec::SmallVec::<[(Id, Id); 4]>::new();
            if let Some(receiver) = &f.receiver {
                let id = if receiver.owner == text::STR_REF {
                    g.reference_parameter()
                } else if let Some(key) = text::opaque(&receiver.owner) {
                    products::opaque(g, key, false)
                } else {
                    let id = g.port();
                    if let Some(layout) = d.attached.layouts.get(&receiver.owner) {
                        let shape = d.shapes.get(&receiver.owner)?;
                        annotate_structure(
                            g,
                            id,
                            shape.receiver(&receiver.owner, layout),
                            &mut variables,
                        );
                    }
                    id
                };
                for premise in receiver.inherited.iter() {
                    // The method receiver is the key of the required dictionary.
                    // Requesting evidence does not call a method or emit its row.
                    let fixed = products::nominal(d, g, premise.owner, true)?;
                    let out = g.port();
                    g.elements.push((
                        fixed,
                        Some(Selector {
                            collection: false,
                            explicit: true,
                            consumed: Box::default(),
                            member: None,
                            port: id,
                            rows: Vec::new(),
                            declaration: Some(premise.role.clone()),
                        }),
                        out,
                    ));
                }
                params.insert(&receiver.name, id);
                args.push((id, if f.params.is_empty() { now } else { g.row() }));
            }
            let mut scalar_stages = None;
            for (index, param) in f.params.iter().enumerate() {
                let stage = if index + 1 == f.params.len() {
                    now
                } else {
                    g.row()
                };
                let id = match bind_parameter(
                    d,
                    g,
                    &mut params,
                    &mut defaults,
                    param,
                    stage,
                    (false, &mut variables, || {
                        *scalar_stages.get_or_insert_with(|| {
                            lexical.is_none()
                                && f.receiver.is_none()
                                && f.local_loop.is_none()
                                && !f.recursive.get()
                                && f.clauses.is_empty()
                                && f.params.iter().all(Param::is_single_scalar_stage)
                        })
                    }),
                )? {
                    Ok(id) => id,
                    Err(e) => return Some(Err(e)),
                };
                args.push((id, stage));
            }
            if !f.clauses.is_empty()
                && let Err(e) = clauses::declare(d, g, f, &variables)
            {
                return Some(Err(d.locate(&f.body, e)));
            }
            let result = if let Some(ty) = &f.result
                && let Some(arrow) = d.returned_arrow(ty)
            {
                match arrow {
                    Ok(arrow) => stored_arrow_port(d, g, arrow)?,
                    Err(e) => return Some(Err(d.locate(ty, e))),
                }
            } else {
                let result = g.port();
                if let Some(ty) = &f.result {
                    if let Some(record) = syntax::named_record_after_row(ty)
                        .or_else(|| d.types_at(ty).aliases.record(ty, true))
                    {
                        products::annotate(
                            d,
                            g,
                            result,
                            record,
                            ValueSite::Result,
                            &mut variables,
                        )?;
                    } else if let Some((contents, _)) = d.reference_result_annotation(ty) {
                        annotate_reference_value(d, g, result, ty, &contents)?;
                    } else {
                        annotate_scoped(d, g, result, ty, ValueSite::Result, &mut variables)?;
                    }
                } else {
                    g.pending_result(result);
                }
                result
            };
            let mut root = result;
            for (input, stage) in args.into_iter().rev() {
                let latent = if stage == now { returned } else { stage };
                root = g.arrow(input, root, latent);
            }
            if signed {
                g.signed_header(root);
            }
            (root, result)
        };
        if let Some(ty) = &f.result
            && let Some(bound) = g.written_scalar_result(result)
        {
            g.result_demand_site(d, result, bound, ty);
        }
        let public = lexical.map_or(root, |scope| scope.lift(g, root));
        if let Some(scope) = lexical {
            g.environment.clone_from(&scope.inputs);
        }
        g.members.push(public);
        locals.insert(std::ptr::from_ref(f), root);
        // Keep the written constructor header with its own body. Only
        // forwarding an inferred result needs the solved public type.
        bodies.push((params, result, now, root, defaults, higher));
    }
    if let Some(scope) = lexical {
        locals.extend(&scope.enclosing);
        for (params, ..) in &mut bodies {
            scope.extend(params, &locals);
        }
    }
    if let [f] = fs
        && f.recursive.get()
        && f.receiver.is_none()
        && f.params.len() >= 2
    {
        g.simple_value_bindings = Some(Vec::new());
    }
    let mut dots = Vec::new();
    let mut results = smallvec::SmallVec::<[(Id, Id); 1]>::new();
    for (f, (params, result, now, root, defaults, _)) in fs.iter().zip(&bodies) {
        g.enter_module(&f.body);
        let mut source = Source {
            marker: None,
            d,
            position: f.position,
            params,
            locals: &locals,
            g,
            dots: &mut dots,
            in_arm: false,
            owner: lexical.map_or_else(
                || schedule.ids[&std::ptr::from_ref(*f)],
                |scope| scope.owner,
            ),
            schedule,
        };
        source.defaults(defaults)?;
        let out = if let Some(h) = f.local_loop.as_deref() {
            let input = source.g.callable(*root).input;
            let action = *source.g.computations.get(&input)?;
            source.handle(h.clone(), action, input, *now, handler::Site::Function)?
        } else if f.clauses.is_empty() {
            #[cfg(test)]
            let _capture = (fs.len() == 1 && lexical.is_none())
                .then(|| events::begin(source.g, f, *root))
                .flatten();
            source.expr(&f.body, *now)?
        } else {
            let mut statements = f
                .body
                .children()
                .skip(f.clauses.len())
                .filter(|stmt| stmt.kind() != K::BlockStatementSeparator)
                .peekable();
            source.statements(&mut statements, *now)?
        };
        g.settle(out);
        let checked = g.expected(out, *result);
        // A source-level witness belongs to this body occurrence, not
        // the ordinary result port that another expression can reuse.
        // If an expected-type cast opened a separate boundary, let the
        // normal conversion checker decide instead.
        if checked == out
            && f.clauses.is_empty()
            && f.local_loop.is_none()
            && let Some(expression) = g.source_closure(&f.body)
            && let Some(conflict) = g.source_closure_result_error(*result, expression)
        {
            return Some(Err(d.locate(&f.body, conflict.diagnostic(d, &f.body))));
        }
        results.push((checked, *result));
        g.body_result(checked, *result);
    }
    g.finish_results(bodies.iter().map(|body| body.1));
    let valid = handler::collected_body(d, &locals, g, dots, schedule, trial)?;
    if valid {
        // The last expression can itself be a call whose argument plan
        // was just settled. Export its origin with the result arrow.
        for (checked, result) in results {
            if g.is_block_document(checked) {
                g.mark_block_document(result);
            }
        }
        g.close_uses();
        for (f, (params, _, _, root, ..)) in fs.iter().zip(&bodies) {
            g.column_domains(f, *root, params);
        }
        handler::check_defaults(d, g, schedule)?;
    }
    // A failed unary dictionary also fails the generic element shape
    // check. Prefer the actual selection evidence in that case.
    if let Some(issue) = g
        .selection_error
        .take_if(|e| valid || matches!(e, SelectionError::Unary(..)))
    {
        let site = &fs[0].body;
        return Some(Err(d.locate(site, issue.diagnostic(site))));
    }
    if !valid {
        if let Some(site) = &g.order_error {
            let mut err = mismatch(site);
            if super::super::super::yumark::command_site(site).is_none()
                && let Some(span) = super::super::super::origin_range(site)
            {
                err.range = span;
            }
            return Some(Err(d.locate(site, err)));
        }
        let site = &fs[0].body;
        // A written signature is checked by the source solver, even when
        // the group also qualifies for a scalar entry. Only wholly inferred
        // recursive groups share the branch image checker's diagnostic.
        let inferred_entry = fs[0].entry.is_some()
            && fs.iter().all(|f| {
                f.result.is_none()
                    && matches!(f.params.as_slice(), [Param::Pattern { node, .. }]
                if node.last_child().is_some_and(|n| n.kind() == K::IdentifierPattern))
            });
        let mut issue = if g.has_script_family(d.lib.exports.acts.len()) || inferred_entry {
            stored::inconsistent(site)
        } else {
            mismatch(site)
        };
        // Keep the SCC diagnostic, but retain the incompatible shapes
        // recorded on a projection before the solve failed.
        if let Some(field) = schedule.invalid.as_mut()
            && matches!(field.cause, Cause::Unknown(_))
        {
            issue.shape = field.shape.take();
        }
        return Some(Err(d.locate(site, g.explain(d, issue))));
    }
    // §5.5b. Check the entire SCC before opening any of its schemes.
    if let Err(e) = g.check_binding_arrow_rows(d) {
        return Some(Err(e));
    }
    let mut conversions = HashMap::new();
    for (now, row, allowed, mut lifts) in checks {
        let catalog = &d.effects.catalog;
        lifts.retain(|&(source, _)| g.visible(now).contains(&catalog.error_op(source)));
        if g.known(now, catalog).iter().any(|&p| {
            !allowed.allows(p)
                && !lifts
                    .iter()
                    .any(|&(source, _)| catalog.error_op(source).parent == p)
        }) {
            return Some(Err(d.locate(&row, mismatch(&row))));
        }
        g.defer_limit(d, now, &row, allowed);
        if !lifts.is_empty() {
            conversions.insert(now, lifts.into_boxed_slice());
        }
    }
    // Save the producers before SCC collapse remaps their IDs. Each
    // function gets its own input bindings and shares one reverse graph.
    // A body returning a polymorphic closure can have no named
    // parameters itself and still own open dictionary requirements.
    let dispatch = g.prepare_dispatch(
        !g.elements.is_empty() || bodies.iter().any(|(params, ..)| !params.is_empty()),
    );
    if fs.len() > 1 {
        g.collapse_cycles();
    }
    let schemes = bodies
        .into_iter()
        .zip(fs)
        .zip(g.members.iter())
        .map(|(((params, _, now, root, _, higher), f), &public)| {
            let mut shared = Vec::new();
            let mut scheme = g.generalize_shared(
                public,
                dispatch
                    .as_ref()
                    .filter(|p| p.tracks_roles())
                    .map(|_| &mut shared),
            )?;
            scheme.higher = higher.map(|h| h.public(d, &scheme.ty));
            scheme.dispatch = dispatch
                .as_ref()
                .and_then(|p| p.bind(&f.body, &params, &shared));
            scheme.error_lifts = conversions.remove(&now).unwrap_or_default();
            scheme.live_variables = g.live_variables(root);
            scheme.callback_sources = g.callback_sources(&params);
            scheme.fresh_callbacks = g.fresh_callbacks(&params, &f.body);
            if params.values().any(|&id| g.is_arrow(id)) {
                scheme.scalar_bindings = g.scalar_bindings(&f.body);
            }
            #[cfg(test)]
            if fs.len() == 1 && lexical.is_none() {
                graph::source_probe::record(g, d, f, &params, public, &scheme);
            }
            #[cfg(test)]
            if !scheme.callback_sources.is_empty() {
                scheme.transfers = g.transfers(&params, &scheme.callback_sources);
            }
            Some(scheme)
        })
        .collect::<Option<Vec<_>>>();
    #[cfg(test)]
    let schemes = schemes.map(|s| state::attach(s, fs, d));
    Some(Ok(
        schemes.map_or(Component::LocalLayouts, Component::Exported)
    ))
}

// Lambda scope starts with the captured environment. Its header has
// already been checked for duplicates, so it can shadow outer bindings.
fn bind_parameter(
    d: &Driver<'_>,
    g: &mut Graph,
    params: &mut LexicalPorts,
    defaults: &mut Vec<products::Fallback>,
    param: &Param,
    stage: Id,
    (shadow, variables, allow_scalar_rebinding): (
        bool,
        &mut HashMap<String, Id>,
        impl FnOnce() -> bool,
    ),
) -> Option<Check<Id>> {
    let id = match param {
        Param::Unit => {
            let id = g.port();
            g.require(id, Bound::UNIT);
            id
        }
        Param::Pattern {
            node,
            effective,
            optional_record,
            ..
        } => {
            if let Some(plan) = d.checked_scalar_bindings.get(node) {
                if !shadow && plan.names.iter().any(|name| params.contains_key(name)) {
                    return None;
                }
                let id = g.port();
                if let Err(e) = annotate_parameter(d, g, id, &plan.ty, variables)? {
                    return Some(Err(e));
                }
                params.extend(plan.names.iter().map(|name| (name, id)));
                return Some(Ok(id));
            }
            match d.tuple_binding(node) {
                Ok(Some(plan)) => {
                    let id = g.port();
                    products::bind_tuple_choices(g, params, plan, id);
                    return Some(Ok(id));
                }
                Ok(None) => (),
                Err(e) => return Some(Err(e)),
            }
            let bindings::BindingShape {
                head,
                annotation: written,
                aliases,
            } = effective.open(node)?;
            if head.kind() != K::IdentifierPattern {
                let id = g.port();
                if let Some(ty) = &written {
                    // A product annotation checks the input rather than a
                    // projection. It does not open a new permission boundary.
                    if annotation(ty).is_some() {
                        return None;
                    }
                    if head.kind() == K::ListPattern && d.annotation_open_list(ty).is_some() {
                        if let Err(e) = annotate_parameter(d, g, id, ty, variables)? {
                            return Some(Err(e));
                        }
                    } else if head.kind() == K::ListPattern && primitive(d, ty).is_some() {
                        return Some(Err(super::super::mismatch(ty)));
                    } else {
                        annotate_scoped(d, g, id, ty, ValueSite::Parameter, variables)?;
                    }
                }
                if *optional_record {
                    g.automatic.insert(id);
                }
                if let Err(e) =
                    products::bind_parameter_head(d, g, params, &head, id, stage, defaults)?
                {
                    return Some(Err(e));
                }
                products::bind_aliases(g, params, aliases, id, None);
                return Some(Ok(id));
            }
            if let Some(name) = references::key(&head) {
                if written.is_some() {
                    return None;
                }
                let input = g.reference_parameter();
                if params.insert(name, input).is_some() && !shadow {
                    return None;
                }
                if !shadow && aliases.iter().any(|(name, _)| params.contains_key(name)) {
                    return None;
                }
                products::bind_aliases(g, params, aliases, input, None);
                return Some(Ok(input));
            }
            let name = identifier_text(&head).ok()?;
            if matches!(name.as_ref(), "true" | "false") || spellings(&head.green()).count() != 1 {
                return None;
            }
            let id = if let Some(ty) = written {
                // §4.2. Reuse the input itself, including when the first
                // occurrence was inside another parameter's nominal head.
                if let Some(key) = syntax::parameter_variable(&ty) {
                    *variables.entry(key).or_insert_with(|| g.port())
                } else {
                    let id = g.port();
                    if let Err(e) = annotate_parameter(d, g, id, &ty, variables)? {
                        return Some(Err(e));
                    }
                    if !shadow
                        && name != "_"
                        && let Some(owner) = g.declared_owner(id)
                        && !d.bundled.has_structure(owner)
                        && d.shapes.get(owner).is_some_and(|shape| shape.named_struct)
                        && d.attached
                            .layouts
                            .get(owner)
                            .is_some_and(|layout| layout.arity == 0)
                    {
                        // The old flat spelling remains the witness for
                        // Display. For field reads the lexical linker can
                        // also certify a written, unapplied structure path
                        // or an imported constructor name. Use its original
                        // site and the owner just put on this exact port.
                        let direct = ty.first_child().is_none()
                            && d.link.is_none_or(|link| link.flat)
                            && tokens(&ty).next().is_some_and(|token| {
                                token.kind() == K::Identifier && token.text() == owner
                            })
                            && spellings(&ty.green()).count() == 1;
                        let linked = super::super::super::aliases::atomic(&ty)
                            && d.link.and_then(|link| link.structure_annotation(&ty))
                                == Some(owner);
                        if (direct || linked)
                            && let Some(declaration) =
                                node.ancestors().find(|n| n.kind() == K::BindingStatement)
                        {
                            g.written_structure_inputs.insert(
                                id,
                                graph::WrittenStructureInput {
                                    declaration,
                                    direct_display: direct,
                                },
                            );
                        }
                    }
                    id
                }
            } else {
                g.port()
            };
            if name != "_" {
                if !shadow && params.contains_key(&name) && !allow_scalar_rebinding() {
                    return None;
                }
                params.insert(name, id);
            }
            if !shadow && aliases.iter().any(|(name, _)| params.contains_key(name)) {
                return None;
            }
            products::bind_aliases(g, params, aliases, id, None);
            id
        }
    };
    Some(Ok(id))
}

fn annotate_structure(
    g: &mut Graph,
    id: Id,
    attached::OpenStructure { name, layout, args }: attached::OpenStructure,
    variables: &mut HashMap<String, Id>,
) {
    let tuple = g.port();
    let mut columns = Product::new();
    for (index, var) in args.into_iter().enumerate() {
        let port = if layout.rows[index] {
            let row = match var {
                Some(key) => *variables
                    .entry(format!("row:{key}"))
                    .or_insert_with(|| g.row()),
                None => g.row(),
            };
            data_fields::row_argument(g, row)
        } else {
            match var {
                Some(key) => *variables.entry(key).or_insert_with(|| g.port()),
                None => g.port(),
            }
        };
        columns.insert(
            Field::Index(index),
            g.nominal_slot(&layout, index, port, false),
        );
    }
    g.product(tuple, columns, false);
    let head = Head {
        owner: Nominal::projected(&name, layout.id),
        name: name.into(),
        layout: Some(layout),
    };
    g.annotate_variant(id, head, tuple);
}

fn annotate_reference_value(
    d: &Driver<'_>,
    g: &mut Graph,
    id: Id,
    ty: &Node,
    contents: &Node,
) -> Option<()> {
    let (center, _) = g.annotate_reference(id);
    annotate_value(d, g, center, contents, true)?;
    g.reference_checks.push(ty.clone());
    Some(())
}

fn annotate_value(d: &Driver<'_>, g: &mut Graph, id: Id, ty: &Node, input: bool) -> Option<()> {
    annotate_scoped(
        d,
        g,
        id,
        ty,
        ValueSite::Ordinary(input),
        &mut HashMap::new(),
    )
}

#[derive(Clone, Copy)]
enum ValueSite {
    Ordinary(bool),
    Parameter,
    Result,
    ResultPart,
}

impl ValueSite {
    fn input(self) -> bool {
        matches!(self, Self::Parameter | Self::Ordinary(true))
    }

    fn header(self) -> bool {
        !matches!(self, Self::Ordinary(_))
    }

    fn component(self) -> Self {
        match self {
            Self::Result => Self::ResultPart,
            other => other,
        }
    }
}

fn annotate_scoped(
    d: &Driver<'_>,
    g: &mut Graph,
    id: Id,
    ty: &Node,
    site: ValueSite,
    variables: &mut HashMap<String, Id>,
) -> Option<()> {
    let input = site.input();
    if site.header()
        && let Some(key) = syntax::value_variable(ty)
    {
        let value = g.header_variable(variables, Some(key), input)?;
        g.bind_named_value(id, value);
        return Some(());
    }
    if site.header()
        && let Some((path, key)) = d.open_collection(ty)
    {
        let leaf = g.header_variable(variables, key, input)?;
        return data_fields::bind_collection(d, g, id, &path, leaf, input);
    }
    let scope = d.types_at(ty);
    if let Some(declared) = scope.aliases.plain_at(ty) {
        return annotate_scoped(d, g, id, &declared, site, variables);
    }
    if let Some(tags) = super::super::symbols::annotation(ty) {
        return symbols::annotate(d, g, id, &tags, variables, input);
    }
    if let Some(term) = d.mixed_annotation(ty, site.header()) {
        for arg in &term.args {
            if let kinds::Head::Param(name) = &arg.head {
                g.header_variable(variables, Some(name.clone()), input)?;
            }
        }
        return g.annotate_structure(d, id, &term, variables);
    }
    if d.attached.kinds.annotation(d, ty) && !kinds::applied(ty) {
        let written = kinds::Term::read(d, ty).ok()?;
        // A first-order alias in an ordinary signature shares the same
        // binders as the callback's endpoints, including rigid results.
        let mut local = HashMap::new();
        let vars = if site.header() { variables } else { &mut local };
        // Bind the declared shape here just like a literal list or tuple
        // annotation. Separate incoming and outgoing shapes would leave
        // the projection with a fresh variable even for a fixed leaf.
        if !written.higher_order(d) {
            use kinds::{Constructor as C, Head as H};
            match (&written.head, written.args.as_slice()) {
                (H::Known(C::Enum(owner)), [item])
                    if d.lib
                        .option_tags()
                        .is_some_and(|[just, _]| just.owner == *owner) =>
                {
                    let center = g.annotated_component(d, item, vars)?;
                    g.annotate_variant(
                        id,
                        Head {
                            owner: Nominal::Enum(*owner),
                            name: d.types.enum_name(*owner).into(),
                            layout: None,
                        },
                        center,
                    );
                    return Some(());
                }
                (H::Known(C::List), [item]) => {
                    let center = g.annotated_component(d, item, vars)?;
                    g.bind_list(id, center, input);
                    g.set_container(id, ty);
                    return Some(());
                }
                (H::Known(C::Tuple(n)), items) if *n == items.len() => {
                    let mut fields = Product::new();
                    for (i, item) in items.iter().enumerate() {
                        fields.insert(Field::Index(i), g.annotated_component(d, item, vars)?);
                    }
                    g.product(id, fields, false);
                    return Some(());
                }
                _ => {}
            }
        }
        let target = g.term_port(d, &written, vars, false, None)?;
        g.flow(id, target);
        // The explicitly annotated nominal parameters are also the
        // view exported for alternatives without a payload witness.
        if input
            || matches!(written.head, kinds::Head::Known(kinds::Constructor::Enum(i))
            if d.attached.kinds.enum_fields.contains_key(&i))
        {
            let supplied = g.term_port(d, &written, vars, true, None)?;
            g.flow(supplied, id);
        }
        return Some(());
    }
    // Share the written identifier across the ordered annotation tests.
    let green = ty.green();
    let type_name = identifier_token(&green, ty.kind());
    let mut parts = ty.children().peekable();
    let row = parts.next_if(|p| p.kind() == K::BracketRow);
    if let Some(group) = parts.next_if(|p| p.kind() == K::ParenthesizedTypeGroup) {
        if parts.next().is_some() || tokens(ty).next().is_some() {
            return None;
        }
        if group.first_child().is_none() {
            g.annotate(id, Bound::UNIT);
        } else if !syntax::comma(&group) && group.children().count() == 1 {
            // A grouping does not introduce a different final-result
            // value. Only tuple components below have their own ports.
            annotate_scoped(d, g, id, &group.first_child()?, site, variables)?;
        } else {
            let mut items = Product::new();
            for (index, component) in group.children().enumerate() {
                let port = g.port();
                annotate_scoped(d, g, port, &component, site.component(), variables)?;
                items.insert(Field::Index(index), port);
            }
            // An annotation demands all indices, including on a parameter
            // returned untouched. The producer is checked by the incoming edge.
            g.declared_record_presence.entry(id).or_insert_with(|| {
                // Positions carry nested views but are not named record demands.
                let written = items.keys().cloned().map(|key| (key, false)).collect();
                Arc::new(defaults::RecordPresence { written })
            });
            g.product(id, items, false);
        }
    } else if let Some(bound) = scope
        .aliases
        .ordinary_scalar_annotation_at(ty)
        .and_then(scalar_alias_bound)
    {
        // A nearer alias already resolved this annotation. Do not pick an
        // outer nominal layout merely because its spelling is identical.
        g.annotate(id, bound);
        g.demand_site(d, id, bound, ty, OriginKind::TypeAnnotation);
    } else if d.standard_str_annotation(ty) {
        let bound = Bound::scalar(Base::Str);
        g.annotate(id, bound);
        g.demand_site(d, id, bound, ty, OriginKind::TypeAnnotation);
    } else if let Some((_, contents, _)) = d.reference_annotation(ty) {
        annotate_reference_value(d, g, id, ty, &contents)?;
    } else if let Some(group) = scope
        .aliases
        .record(ty, false)
        .or_else(|| one(ty, K::NamedRecordType).ok())
    {
        products::annotate(d, g, id, group, site, variables)?;
    } else if ty.first_child().is_none()
        && type_name == Some("range")
        && d.lib.standard_entry
        && scope.owner("range") == d.lib.exports.owner("range")
    {
        g.annotate(id, Bound::RANGE);
    } else if let Some((head, arg)) = enums::unary_annotation(d, ty) {
        if let Some(bound) = primitive(d, &arg) {
            g.enum_bound(id, head, bound);
        } else {
            let payload = g.port();
            if site.header()
                && let Some((_, variable)) = d.open_enum_parameter(ty)
            {
                let value = g.header_variable(variables, Some(variable), input)?;
                g.bind_named_value(payload, value);
            } else {
                annotate_value(d, g, payload, &arg, input)?;
            }
            g.annotate_variant(id, head, payload);
        }
    } else if let Some(name) = type_name
        && let Some(owner) = if parts.peek().is_some_and(|p| p.kind() == K::TypePathTail) {
            let owner = d
                .qualified_result_annotation(ty)
                .map(|(owner, _)| owner)
                .or_else(|| d.closed_enum_annotation(ty));
            if owner.is_some() {
                while parts.next_if(|p| p.kind() == K::TypePathTail).is_some() {}
            }
            owner
        } else {
            scope.owner(name)
        }
        && d.types.layout(owner).0 == parts.clone().count()
        && parts.clone().all(|p| p.kind() == K::TypeApplyArgument)
    {
        // The annotation fixes every position, including the parameters
        // that are never projected by the body. An incoming edge alone
        // loses the negative demand for such a parameter.
        let mut items = Product::new();
        for (index, part) in parts.enumerate() {
            let item = g.port();
            annotate_value(d, g, item, &one(&part, K::TypeExpression).ok()?, input)?;
            items.insert(Field::Index(index), item);
        }
        let args = g.port();
        g.product(args, items, false);
        g.annotate_variant(
            id,
            Head {
                owner: Nominal::MultiEnum(owner),
                layout: None,
                name: d.types.enum_name(owner).into(),
            },
            args,
        );
    } else if let Some(item) = list_item(d, ty) {
        g.pin_list(id, item, input);
        g.set_container(id, ty);
    } else if let Ok(arg) = d.annotation_list_argument(ty) {
        let center = g.port();
        let item = one(&arg, K::TypeExpression).ok()?;
        annotate_scoped(d, g, center, &item, site.component(), variables)?;
        if let Some(Nominal::Enum(owner) | Nominal::MultiEnum(owner)) =
            g.declared_head(center).map(|h| &h.owner)
            && d.types.layout(*owner).0 != 0
            && !d.covariant_enum(*owner)
        {
            g.enum_lists.push((ty.clone(), *owner));
        }
        g.bind_list(id, center, input);
        g.set_container(id, ty);
    } else if let Some(closed) = d.closed_structure_annotation(ty) {
        if !closed.layout.positional
            && closed.args.iter().any(|a| {
                matches!(
                    a,
                    attached::StructureArgument::Fixed(_, attached::Upper::Scalar(_))
                )
            })
        {
            g.closed_record_annotations.insert(id, ty.clone());
        }
        let tuple = g.port();
        let mut fields = Product::new();
        for (i, argument) in closed.args.into_iter().enumerate() {
            let arg = match argument {
                attached::StructureArgument::Open(key) => {
                    let port = if site.header() {
                        g.header_variable(variables, key, input)?
                    } else if key.is_none() {
                        g.port()
                    } else {
                        // Ordinary ascriptions may contain holes, but must
                        // not introduce named type binders.
                        return None;
                    };
                    g.nominal_slot(&closed.layout, i, port, false)
                }
                attached::StructureArgument::Fixed(_, attached::Upper::Nominal(key)) => {
                    products::nominal(d, g, key, false)?
                }
                attached::StructureArgument::Fixed(argument, attached::Upper::Scalar(base)) => {
                    let value = g.port();
                    let bound = Bound::scalar(base);
                    g.annotate(value, bound);
                    g.demand_site(d, value, bound, &argument, OriginKind::TypeAnnotation);
                    value
                }
                attached::StructureArgument::Sequence(argument) => {
                    let value = g.port();
                    annotate_scoped(d, g, value, &argument, site.component(), variables)?;
                    value
                }
            };
            fields.insert(Field::Index(i), arg);
        }
        g.product(tuple, fields, false);
        let head = Head {
            owner: Nominal::Projected(closed.layout.id),
            name: closed.name.into(),
            layout: Some(closed.layout),
        };
        g.annotate_variant(id, head, tuple);
    } else if let Some(link) = d.link
        && let Some(name) = link.structure_annotation(ty)
    {
        let layout = d.attached.layouts.get(name)?;
        if layout.arity != 0 {
            return None;
        }
        let structure = d.shapes.get(name)?.receiver(name, layout);
        annotate_structure(g, id, structure, &mut HashMap::new());
    } else if type_name.is_some()
        && ty
            .children()
            .all(|n| matches!(n.kind(), K::BracketRow | K::TypePathTail))
        && let Some(head) = errors::head(d, ty)
    {
        let item = g.literal(Bound::NEVER);
        g.annotate_variant(id, head, item);
    } else if parts.peek().is_some_and(|p| p.kind() == K::TypePathTail) {
        let (module, leaf) = linked::member(type_name?.to_owned(), parts.next()?, parts).ok()?;
        let name = format!("{module}::{}", identifier(&leaf).ok()?);
        let demand = if let Some(key) = text::opaque(&name) {
            products::opaque(g, key, false)
        } else {
            let layout = d.attached.layouts.get(&name)?;
            if layout.arity != 0 || !d.bundled.has_structure(&name) {
                return None;
            }
            products::nominal(d, g, layout.id, false)?
        };
        g.flow(id, demand);
    } else if parts.peek().is_none()
        && let Some(name) = type_name
        && let Some(key) = text::opaque(d.annotated_layout(ty, name))
    {
        let demand = products::opaque(g, key, false);
        g.flow(id, demand);
    } else if parts.next().is_none()
        && let Some(name) = type_name
        && let Some(layout) = d
            .attached
            .layouts
            .get(d.annotated_layout(ty, name))
            .filter(|l| l.arity == 0)
    {
        let name = d.annotated_layout(ty, name);
        let args = g.port();
        g.product(args, Product::new(), false);
        let head = Head {
            owner: Nominal::Projected(layout.id),
            name: name.into(),
            layout: Some(layout.clone()),
        };
        g.annotate_variant(id, head, args);
    } else if let Some((term, _)) = d.applied_record_term(ty) {
        // AppliedItems.input_iff. A concrete argument demands the payload
        // at its own path, even if the callee never reads that field.
        g.annotate_structure(d, id, &term, variables)?;
    } else if scope.top_annotation(ty) {
        g.annotate_top(id);
    } else if matches!(site, ValueSite::Result) && explicit_bottom_result(d, ty) {
        // §4.1. Only after ordinary alias and nominal resolution, put
        // the written bottom cap on the final result. The absence of
        // an annotation still has no upper bound; latent rows are unchanged.
        g.annotate(id, Bound::NEVER);
        g.demand_site(d, id, Bound::NEVER, ty, OriginKind::TypeAnnotation);
    } else if row.is_some() || ty.first_child().is_none() {
        if let Some(b) = result_bound(d, ty)? {
            g.annotate(id, b);
            g.demand_site(d, id, b, ty, OriginKind::TypeAnnotation);
        }
    } else {
        return None;
    }
    Some(())
}

// A returned arrow has the same value checks as a stored one. Connect
// its stages from the final result outwards without emitting their rows.
fn stored_arrow_port(d: &Driver<'_>, g: &mut Graph, arrow: StoredArrow) -> Option<Id> {
    let endpoint = |g: &mut Graph, (site, ty): &(Node, Payload)| {
        let id = g.port();
        match *ty {
            Payload::Top => g.annotate_top(id),
            Payload::Scalar(bound) => {
                g.annotate(id, bound);
                g.demand_site(d, id, bound, site, OriginKind::TypeAnnotation);
            }
            _ => return None,
        }
        Some(id)
    };
    let mut result = endpoint(g, &arrow.output)?;
    for stage in arrow.stages.into_iter().rev() {
        let input = endpoint(g, &stage.input)?;
        let row = g.row();
        g.binding_arrows.push((stage.ty, result));
        result = g.arrow(input, result, row);
        g.callable(result);
        if let Some((site, permission)) = stage.limit
            && !matches!(permission, Permission::Hidden | Permission::Glob)
        {
            g.binding_arrow_rows.push((row, site, permission));
        }
    }
    Some(result)
}

fn annotate_parameter(
    d: &Driver<'_>,
    g: &mut Graph,
    id: Id,
    ty: &Node,
    variables: &mut HashMap<String, Id>,
) -> Option<Check<()>> {
    // Parentheses around a callback's whole type do not turn the
    // parameter into an ordinary stored value. Keep its own arrow and row.
    let grouped = syntax::transparent_type_group(ty, false).filter(|inner| {
        inner
            .last_child()
            .is_some_and(|tail| tail.kind() == K::TypeArrowTail)
    });
    let ty = grouped.as_ref().unwrap_or(ty);
    if let Some(tags) = super::super::symbols::annotation(ty) {
        symbols::annotate(d, g, id, &tags, variables, true)?;
        return Some(Ok(()));
    }
    if d.attached.kinds.annotation(d, ty)
        && kinds::applied(ty)
        && !ty
            .children()
            .any(|t| matches!(t.kind(), K::TypeArrowTail | K::BracketRow))
    {
        // Each argument keeps its own shape until constructor matching.
        // Merging the inputs here loses the distinct heads of a failed join.
        g.opaque_application(id, ty);
        return Some(Ok(()));
    }
    if let Some(arrow) = ty.last_child().filter(|t| t.kind() == K::TypeArrowTail) {
        let cb = match d.open_callback(ty, arrow.clone()) {
            Ok(cb) => cb,
            Err(e) if matches!(e.cause, Cause::Unsupported(_)) => return None,
            Err(e) => return Some(Err(e)),
        };
        let mut endpoint = |node: &Node| {
            let key = super::super::super::acts::variable(node).ok()?;
            Some(*variables.entry(key).or_insert_with(|| g.port()))
        };
        let input = endpoint(ty);
        let output = endpoint(&one(&arrow, K::TypeExpression).ok()?);
        let f = g.parameter_arrow(id, input, output);
        if let Some(input) = cb.input {
            products::annotate_endpoint(d, g, f.input, input, false)?;
        }
        if let Some(output) = cb.output {
            products::annotate_endpoint(d, g, f.output, output, true)?;
        }
        if !matches!(cb.grant.permission, Permission::Hidden) {
            g.callback_rows.insert(f.latent);
            g.grants.insert(f.latent, cb.grant);
        }
    } else if let Some(row) = annotation(ty) {
        let grant = match d.computation_grant(row) {
            Ok(grant) => grant,
            Err(e) if matches!(e.cause, Cause::Unsupported(_)) => return None,
            Err(e) => return Some(Err(e)),
        };
        annotate_scoped(d, g, id, ty, ValueSite::Parameter, variables)?;
        let r = g.row();
        g.computations.insert(id, r);
        g.grants.insert(r, grant);
        g.written_computation_inputs.insert(id);
    } else if let Some(item) = d.annotation_open_list(ty) {
        let center = match item {
            Some(key) => *variables.entry(key).or_insert_with(|| g.port()),
            None => g.port(),
        };
        g.bind_list(id, center, true);
        g.set_container(id, ty);
    } else if let Some((row, contents, _)) = d.reference_annotation(ty) {
        let (center, latent) = g.annotate_reference(id);
        annotate_value(d, g, center, &contents, true)?;
        if let Some(row) = row {
            let shared = *variables.entry(format!("row:{row}")).or_insert(latent);
            if shared != latent {
                g.include(latent, shared);
                g.include(shared, latent);
            }
        }
    } else if let Some(structure) = d.open_structure(ty) {
        annotate_structure(g, id, structure, variables);
    } else {
        annotate_scoped(d, g, id, ty, ValueSite::Parameter, variables)?;
    }
    Some(Ok(()))
}

pub(in super::super) fn annotation(ty: &Node) -> Option<Node> {
    ty.first_child().filter(|n| n.kind() == K::BracketRow)
}

// Only the written built-in bottom at a named function's final result.
// In particular an enum named never and a scalar alias named never
// must continue to use their ordinary nominal or scalar annotation path.
fn explicit_bottom_result(d: &Driver<'_>, ty: &Node) -> bool {
    if ty.children().any(|node| node.kind() != K::BracketRow)
        || !spellings(&ty.green())
            .map(|(kind, _)| kind)
            .eq([K::Identifier])
    {
        return false;
    }
    let Ok(name) = identifier(ty) else {
        return false;
    };
    let scope = d.types_at(ty);
    !scope.declared_type(&name) && scope.aliases.canonical_at(ty, &name) == "never"
}

fn result_bound(d: &Driver<'_>, ty: &Node) -> Option<Option<Bound>> {
    if d.standard_str_annotation(ty) {
        return Some(Some(Bound::scalar(Base::Str)));
    }
    if let Some(other) = ty.children().nth(1) {
        return (other.kind() == K::ParenthesizedTypeGroup
            && other.first_child().is_none()
            && ty.children().count() == 2
            && tokens(ty).next().is_none())
        .then_some(Some(Bound::UNIT));
    }
    if spellings(&ty.green()).count() != 1 {
        return None;
    }
    let name = identifier(ty).ok()?;
    if name == "_" {
        return Some(None);
    }
    let scope = d.types_at(ty);
    if scope.aliases.canonical_at(ty, &name) == "unit" {
        return Some(Some(Bound::UNIT));
    }
    Some(Some(Bound::scalar(scope.aliases.primitive_at(ty, &name)?)))
}

fn list_item(d: &Driver<'_>, ty: &Node) -> Option<Bound> {
    Some(Bound::scalar(d.annotation_scalar_element(ty).ok()?))
}

fn linked_alias_bound(d: &Driver<'_>, ty: &Node) -> Option<Bound> {
    scalar_alias_bound(d.types_at(ty).aliases.linked_scalar_at(ty)?)
}

fn scalar_alias_bound(name: &str) -> Option<Bound> {
    match name {
        "unit" => Some(Bound::UNIT),
        name => Base::from_name(name).map(Bound::scalar),
    }
}

// A scalar enum application already has an ordinary graph annotation.
// Completeness of the rest of the signature must not depend on whether
// the concrete payload is naked or behind this resolved nominal head.
// Limit the witness to direct value parameters of a non-product enum;
// rows, higher applications and recursive/invariant payloads have their
// own annotation contracts.
pub(super) fn closed_scalar_enum_header(d: &Driver<'_>, ty: &Node) -> bool {
    if !has_tokens(ty, [K::Identifier]) {
        return false;
    }
    let Some(owner) = kinds::direct_enum_owner(d, ty) else {
        return false;
    };
    let (arity, _) = d.types.layout(owner);
    if arity == 0
        || d.lib.exports.enums().contains(&owner)
        || d.types.product_patterns(owner)
        || !d.types.direct_enum_values(owner).iter().all(|&value| value)
    {
        return false;
    }
    let mut parts = ty.children();
    // The ordinary multi-parameter annotation currently consumes an
    // unqualified head. Do not widen qualification or computation rows.
    parts.clone().count() == arity
        && parts.all(|arg| {
            if arg.kind() != K::TypeApplyArgument {
                return false;
            }
            let Ok(item) = one(&arg, K::TypeExpression) else {
                return false;
            };
            let item = syntax::transparent_type_group(&item, false).unwrap_or(item);
            if !has_tokens(&item, [K::Identifier]) || item.first_child().is_some() {
                return false;
            }
            // Resolve the scalar at its original lexical position. The
            // spelling alone does not establish that a type is a scalar.
            let Some(base) = identifier(&item)
                .ok()
                .and_then(|name| Base::from_name(&name))
            else {
                return false;
            };
            d.resolved_scalar_center(&item) == Some(base)
                && primitive(d, &item) == Some(Bound::scalar(base))
        })
}

fn primitive(d: &Driver<'_>, ty: &Node) -> Option<Bound> {
    if let Some(bound) = linked_alias_bound(d, ty) {
        return Some(bound);
    }
    if ty.first_child().is_some()
        && super::super::lists::ungroup_element(ty.clone()).is_ok_and(|item| {
            !item
                .first_child()
                .is_some_and(|node| node.kind() == K::BracketRow)
                && d.standard_str_annotation(&item)
        })
    {
        return Some(Bound::scalar(Base::Str));
    }
    let scope = d.types_at(ty);
    if scope.aliases.unit(ty) {
        return Some(Bound::UNIT);
    }
    if ty.first_child().is_some() || spellings(&ty.green()).count() != 1 {
        return None;
    }
    let name = identifier(ty).ok()?;
    if name == "range" && d.lib.standard_entry && scope.owner(&name) == d.lib.exports.owner("range")
    {
        return Some(Bound::RANGE);
    }
    Some(Bound::scalar(scope.aliases.primitive_at(ty, &name)?))
}

enum Reference<'a> {
    Global(&'a Data),
    Port(Id),
}

struct Source<'a, 'lib> {
    marker: Option<(Node, Id)>,
    d: &'a Driver<'lib>,
    params: &'a LexicalPorts,
    locals: &'a HashMap<*const Definition, Id>,
    g: &'a mut Graph,
    dots: &'a mut Vec<handler::Dot>,
    position: Option<usize>,
    in_arm: bool,
    owner: usize,
    schedule: &'a mut Schedule,
}

impl<'a, 'lib> Source<'a, 'lib> {
    fn scoped<'b>(&'b mut self, params: &'b LexicalPorts) -> Source<'b, 'lib> {
        Source {
            marker: self.marker.clone(),
            d: self.d,
            position: self.position,
            locals: self.locals,
            params,
            g: self.g,
            dots: self.dots,
            in_arm: self.in_arm,
            owner: self.owner,
            schedule: self.schedule,
        }
    }

    // A missing computed value may become available in source order.
    // A failed path or ambiguous import cannot become a valid scheme.
    fn resolve(&mut self, name: &str, site: &Node) -> Option<Reference<'a>> {
        match self.d.global_entry(self.position, name, site) {
            Ok(Some((value, key))) => {
                if matches!(value, Data::Function(f) if !f.params.is_empty()) {
                    self.g.record_source_closure(site, site);
                }
                if let Some(s) = key.and_then(|k| self.d.stored.values.get(k)) {
                    return Some(Reference::Port(s.instantiate_at(self.g, Some(site))));
                }
                Some(Reference::Global(value))
            }
            Ok(None) => {
                if let Some(sig) = self
                    .d
                    .attached
                    .results
                    .imported(self.d, self.position, name, site)
                    .map_err(|e| {
                        self.schedule.invalid = Some(self.d.locate(site, e));
                    })
                    .ok()?
                {
                    return self.result_member(sig, site).map(Reference::Port);
                }
                let key = self
                    .d
                    .types_at(site)
                    .resolve(site, None)
                    .map_err(|e| {
                        self.schedule.invalid = Some(self.d.locate(site, e));
                    })
                    .ok()?;
                if let Some(key) = key {
                    return self.constructor(key).map(Reference::Port);
                }
                if self.d.lib.standard_entry
                    && let Some(f) = super::super::dense::Function::lookup(name)
                {
                    return Some(Reference::Port(self.g.numeric(f)));
                }
                // A type visible in annotations need not export its
                // constructor. Check even a dormant, uncalled function.
                if !self.d.lib.exports.opens_constructor(name)
                    && !self.d.lib.escapes.handlers.contains_key(name)
                    && !self
                        .d
                        .shapes
                        .contains_key(self.d.bundled.annotation(name, site))
                {
                    let missing = self
                        .d
                        .locate(site, error(site, Cause::Unknown(name.into())));
                    let owner = self.d.annotated_layout(site, name);
                    if !self.d.bundled.visible(owner, site)
                        || self.position.is_some() && self.d.link.is_some_and(|l| !l.flat)
                    {
                        self.schedule.invalid = Some(missing);
                    } else {
                        self.schedule.missing.get_or_insert(missing);
                    }
                }
                None
            }
            Err(e) if matches!(e.cause, Cause::BeforeInitialization(_)) => None,
            Err(e) => {
                self.schedule.invalid = Some(self.d.locate(site, e));
                None
            }
        }
    }

    fn note_strict_exit(&mut self, id: Id, site: &Node, key: Option<Key>) {
        if let Some(key) = key {
            self.g
                .strict_exit
                .get_or_insert_with(Default::default)
                .insert(id, (site.clone(), key));
        }
    }

    fn completed_expression(&mut self, site: &Node, now: Id) -> Option<(Id, Option<Key>)> {
        let first = self.g.next_port();
        let id = self.expr(site, now)?;
        let exit = self.g.strict_exit.as_ref().and_then(|exits| {
            if id < first {
                return None;
            }
            let (origin, key) = exits.get(&id)?;
            if origin == site
                || site.kind() == K::OperatorChain
                    && single(site).is_ok_and(|operand| {
                        matches!(
                            operand.kind(),
                            K::ParenthesizedExpression
                                | K::IfExpression
                                | K::CaseExpression
                                | K::ListExpression
                                | K::BracedStatementBlockExpression
                                | K::IndentedStatementBlock
                        ) && &operand == origin
                    })
            {
                Some(*key)
            } else {
                None
            }
        });
        Some((id, exit))
    }

    fn expr(&mut self, n: &Node, now: Id) -> Option<Id> {
        self.expr_with(n, |source| source.expression(n, now))
    }

    fn expr_with<T: Copy + Into<CallTarget>>(
        &mut self,
        n: &Node,
        collect: impl FnOnce(&mut Self) -> Option<T>,
    ) -> Option<T> {
        self.g.erase_source_closure(n);
        let id = collect(self)?;
        if self.g.source_closures_enabled() {
            if n.kind() == K::LambdaExpression || self.member_value(self.params, n) {
                self.g.record_source_closure(n, n);
            } else if self.g.has_source_closures()
                && matches!(
                    n.kind(),
                    K::OperatorChain | K::ParenthesizedExpression | K::MlArgument
                )
                && !(n.kind() == K::ParenthesizedExpression && syntax::comma(n))
                && let Ok(child) = single(n)
                && let Some(producer) = self.g.source_closure(&child)
            {
                self.g.record_source_closure(n, &producer);
            }
        }
        #[cfg(test)]
        events::literal(self.g, n);
        // An immediate, private arrow has neither a scalar
        // representation nor an empty-list occurrence.
        if let CallTarget::Value(port) = id.into() {
            self.g.expression_site(port, n);
        }
        Some(id)
    }

    fn lambda_from(&mut self, n: &Node, supplied: usize, label: Option<&str>) -> Option<Id> {
        if let Err(e) = lambda::validate_from(n, supplied) {
            self.schedule.invalid = Some(self.d.locate(n, e));
            return None;
        }
        let body = n.last_child()?;
        let track = self.in_arm && self.g.begin_lambda();
        let mut env = self.params.clone();
        // This graph has no value port for an addressed delimiter. Hide any
        // outer namesake; explicit reads must use the identity-aware checker.
        if let Some(label) = label {
            env.remove(label);
        }
        let mut params = Vec::new();
        let mut defaults = Vec::new();
        let mut variables = HashMap::new();
        for param in lambda::parameters(n).skip(supplied) {
            let stage = self.g.row();
            let input = match param {
                lambda::Parameter::Name(t) => {
                    if let Some(name) = t.text().strip_prefix('&') {
                        let input = self.g.reference_parameter();
                        env.insert(format!("${name}"), input);
                        input
                    } else {
                        let input = self.g.port();
                        if t.text() != "_" {
                            env.insert(t.text(), input);
                        }
                        input
                    }
                }
                lambda::Parameter::Pattern(pat) => {
                    match bind_parameter(
                        self.d,
                        self.g,
                        &mut env,
                        &mut defaults,
                        &Param::read(pat),
                        stage,
                        (true, &mut variables, || false),
                    )? {
                        Ok(id) => id,
                        Err(e) => {
                            self.schedule.invalid = Some(self.d.locate(n, e));
                            return None;
                        }
                    }
                }
            };
            params.push((input, stage));
        }
        // Defaults run at their own arrow. The body starts only
        // after the final argument has been supplied.
        let latent = params.last()?.1;
        let first_default = self.g.binding_defaults.len();
        let mut closure = self.scoped(&env);
        closure.defaults(&defaults)?;
        let mut output = closure.expr(&body, latent)?;
        if let Some(defaults) = self
            .g
            .binding_defaults
            .get_mut(first_default..)
            .filter(|defaults| !defaults.is_empty())
        {
            let scope = Rc::new(defaults::LambdaBinding {
                inputs: params.iter().map(|&(input, _)| input).collect(),
                origin: n.clone(),
            });
            for site in defaults {
                site.lambda_inputs.push(scope.clone());
            }
        }
        self.g.settle(output);
        self.g.column_lambda(n, supplied, &params, output, env);
        for (input, row) in params.into_iter().rev() {
            output = self.g.arrow(input, output, row);
            self.g.lambda_parameter(output);
        }
        if body.kind() == K::BlockDocumentExpression {
            self.g.mark_block_document(output);
        }
        if track {
            self.g.end_lambda(output, n);
        }
        Some(output)
    }

    fn expression(&mut self, n: &Node, now: Id) -> Option<Id> {
        match n.kind() {
            K::InlineMathExpression | K::BlockMathExpression => self.formula(n, now),
            K::InlineDocumentExpression | K::BlockDocumentExpression | K::Manuscript => {
                self.quoted(n, now)
            }
            K::BracedStatementBlockExpression if syntax::record_literal(n) => {
                self.record(n, now, false)
            }
            K::IndentedStatementBlock | K::BracedStatementBlockExpression => self.block(n, now),
            K::CatchExpression => self.catch(n, now),
            K::CaseExpression => self.case(n, now),
            K::SymbolExpression => self.construct_symbol(n, &[], now),
            K::ForStatement => self.for_in(n, now),
            K::OperatorChain => self.chain(n, now),
            K::ParenthesizedExpression => self.parens(n, now),
            K::ListExpression => {
                let mut items = n.children().peekable();
                if items.peek().is_none() {
                    return Some(self.g.empty_literal());
                }
                let center = self.g.literal_center();
                let mut exit = None;
                for item in items {
                    // §3.2. Fold contributes a lower bound to a fresh
                    // center, never an equality with the source list.
                    let value = if item.kind() == K::ListExpressionSpreadItem {
                        let (source, leaves) =
                            self.completed_expression(&one(&item, K::OperatorChain).ok()?, now)?;
                        exit = exit.or(leaves);
                        self.g.fold_item(source)
                    } else {
                        let (value, leaves) = self.completed_expression(&item, now)?;
                        exit = exit.or(leaves);
                        value
                    };
                    if item.kind() == K::ListExpressionSpreadItem {
                        self.g.flow(value, center);
                    } else {
                        self.g.construction_element(value, center, &item);
                    }
                }
                let id = self.g.sequence(center, true, Container::Literal);
                if self.d.may_use_any {
                    self.g.list_constructions.push((n.clone(), id));
                }
                self.note_strict_exit(id, n, exit);
                Some(id)
            }
            K::RuleExpression | K::RuleLiteral => {
                let plan = self
                    .d
                    .resolve_rule(n, &|name, site| {
                        if self.params.contains_key(name) {
                            return Ok(rule::Piece::Call(name.to_owned(), site.clone(), None));
                        }
                        self.d.parser_reference(
                            name,
                            site,
                            self.d.global_at(self.position, name, site)?.cloned(),
                        )
                    })
                    .ok()?;
                self.parser_plan(plan, n)
            }
            K::LambdaExpression => self.lambda_from(n, 0, None),
            K::MlArgument => self.expr(&single(n).ok()?, now),
            K::YmListMarker => self.g.constant(&super::super::render::list_info(n)?),
            K::IntegerLiteral => Some(self.g.number(Base::Int)),
            K::FloatLiteral => Some(self.g.number(Base::Float)),
            K::StringLiteral => {
                if n.children().any(|p| p.kind() == K::StringInterpolation) {
                    use super::super::super::{format, message::Part};
                    for part in format::parts(n).ok()? {
                        if let Part::Value((field, spec)) = part {
                            let value =
                                self.ordered(now, |source, row| source.expr(&field, row))?;
                            if spec.is_some_and(|f| f.integer()) {
                                self.g.require(value, Bound::scalar(Base::Int));
                            } else {
                                self.g.displays.push((value, Formatting::Display));
                            }
                        }
                    }
                }
                Some(self.g.literal(Bound::scalar(Base::Str)))
            }
            K::IdentifierExpression => {
                if let Some(name) = plain_identifier(n) {
                    return self.name(name, n, now);
                }
                if spellings(&n.green()).count() != 1 {
                    return None;
                }
                if tokens(n).next()?.kind() == K::SigilIdentifier {
                    return self.reference_use(n, now);
                }
                self.name(&identifier(n).ok()?, n, now)
            }
            K::IfExpression | K::PostfixIfExpression => self.conditional(n, now),
            _ => None,
        }
    }

    // Computed let: evaluate once and share the same value and latent
    // ports through every read, including reads through another alias.
    // Do not monomorphize a generalizable reference to a global scheme.
    fn block(&mut self, block: &Node, now: Id) -> Option<Id> {
        let mut statements = block
            .children()
            .filter(|s| s.kind() != K::BlockStatementSeparator)
            .peekable();
        self.block_statements(&mut statements, now, Some(block))
    }

    fn statements(
        &mut self,
        statements: &mut std::iter::Peekable<impl Iterator<Item = Node>>,
        now: Id,
    ) -> Option<Id> {
        self.block_statements(statements, now, None)
    }

    fn block_statements(
        &mut self,
        statements: &mut std::iter::Peekable<impl Iterator<Item = Node>>,
        now: Id,
        block: Option<&Node>,
    ) -> Option<Id> {
        // Expression-only blocks share all incoming names. Detach
        // only when a binding extends the scope for later statements.
        let mut env = std::borrow::Cow::Borrowed(self.params);
        let mut result = None;
        let mut now = now;
        let mut known_prefix = self.g.source_closures_enabled();
        while let Some(stmt) = statements.next() {
            if stmt.kind() != K::Statement {
                return None;
            }
            let item = single(&stmt).ok()?;
            if item.kind() == K::BindingStatement {
                if super::super::super::modules::function(&item) {
                    let group = bindings::Group::read(self.d, self.position, &item)
                        .map_err(|e| self.schedule.invalid = Some(self.d.locate(&item, e)))
                        .ok()?;
                    for _ in 1..group.functions.len() {
                        statements.next()?;
                    }
                    self.local_functions(env.to_mut(), &group)?;
                    self.g.local_groups.push((item, group));
                    result = None;
                    continue;
                }
                // §3c.7. The suffix is the body of a callback, so its
                // effects belong to the callback arrow. Only the marked
                // argument of the enclosing call receives that arrow.
                match bindings::local_binding(&item) {
                    Err(e) => {
                        self.schedule.invalid = Some(self.d.locate(&item, e));
                        return None;
                    }
                    Ok((pat, rhs, Some(marker))) => {
                        let track = self.in_arm && self.g.begin_lambda();
                        let latent = self.g.row();
                        let mut inner = env.as_ref().clone();
                        let mut defaults = Vec::new();
                        let input = match bind_parameter(
                            self.d,
                            self.g,
                            &mut inner,
                            &mut defaults,
                            &Param::read(pat),
                            latent,
                            (true, &mut HashMap::new(), || false),
                        )? {
                            Ok(id) => id,
                            Err(e) => {
                                self.schedule.invalid = Some(self.d.locate(&item, e));
                                return None;
                            }
                        };
                        let mut closure = self.scoped(&inner);
                        closure.defaults(&defaults)?;
                        let result = closure.statements(statements, latent)?;
                        let k = self.g.arrow(input, result, latent);
                        if track {
                            self.g.end_lambda(k, &marker);
                        }
                        let mut caller = self.scoped(&env);
                        caller.marker = Some((marker, k));
                        return caller.ordered(now, |s, r| s.expr(&rhs, r));
                    }
                    Ok((pattern, rhs, None)) => {
                        if known_prefix {
                            known_prefix = one(&pattern, K::IdentifierPattern)
                                .ok()
                                .as_ref()
                                .and_then(plain_identifier)
                                .is_some()
                                && self.known_prefix_value(&env, &rhs);
                        }
                        self.local_parts(env.to_mut(), &item, pattern, rhs, &mut now)?;
                    }
                }
                result = None;
            } else if !self.schedule.shape_only || statements.peek().is_none() {
                // Discarded statements can have opaque effects, e.g. host
                // output. Only the shape query can ignore their values.
                let id = if let Some(block) = block
                    && statements.peek().is_none()
                {
                    let mut exit = None;
                    let id = self.scoped(&env).ordered(now, |s, r| {
                        let (value, leaves) = s.completed_expression(&item, r)?;
                        exit = leaves;
                        Some(value)
                    })?;
                    self.note_strict_exit(id, block, exit);
                    id
                } else {
                    self.scoped(&env).ordered(now, |s, r| s.expr(&item, r))?
                };
                result = Some(id);
                if known_prefix {
                    if statements.peek().is_some() {
                        known_prefix = self.known_prefix_value(&env, &item);
                    } else if let Some(block) = block
                        && let Some(producer) = self.g.source_closure(&item)
                    {
                        self.g.record_source_closure(block, &producer);
                    }
                }
            }
        }
        // Like Driver::sequence, an empty block or a final binding
        // produces unit. Its initializer was checked in the same row.
        Some(result.unwrap_or_else(|| self.g.literal(Bound::UNIT)))
    }

    // Reading a strict lexical value does not start a computation, and
    // a literal lambda does not evaluate its body. Unknown computations
    // in the evaluation prefix must not lend a later expression evidence
    // that the prefix completes.
    fn known_prefix_value(&self, env: &LexicalPorts, value: &Node) -> bool {
        self.member_value(env, value)
            || Self::strict_source_value(value, &|name| {
                if matches!(name, "true" | "false") {
                    return true;
                }
                if let Some(id) = env.get(name) {
                    self.g
                        .locals
                        .get(id)
                        .is_some_and(|local| local.lambda_value && local.applied == 0)
                } else {
                    self.d
                        .global_at(self.position, name, value)
                        .ok()
                        .flatten()
                        .is_some_and(|v| matches!(v, Data::Function(f) if !f.params.is_empty()))
                }
            })
    }

    // The value restriction is about generalization, not evidence that
    // evaluating an expression must supply a value. In particular a
    // partial application can evaluate a non-returning implicit cast.
    // Only literal construction, a known strict lexical read and grouping
    // are used here. Do not descend into tuples or record fields.
    fn strict_source_value(value: &Node, known_name: &impl Fn(&str) -> bool) -> bool {
        match value.kind() {
            K::LambdaExpression | K::IntegerLiteral | K::FloatLiteral => true,
            K::StringLiteral => !value.children().any(|n| n.kind() == K::StringInterpolation),
            K::IdentifierExpression => plain_identifier(value).is_some_and(known_name),
            K::OperatorChain | K::MlArgument => {
                single(value).is_ok_and(|child| Self::strict_source_value(&child, known_name))
            }
            K::ParenthesizedExpression if !syntax::comma(value) => {
                if value.first_child().is_none() {
                    return true;
                }
                single(value).is_ok_and(|child| Self::strict_source_value(&child, known_name))
            }
            _ => false,
        }
    }

    // A condition is itself checked against bool. A literal of another
    // type may invoke a registered, possibly non-returning cast. Keep
    // this evidence strictly to boolean literals through grouping.
    fn known_boolean_test(mut value: Node) -> bool {
        loop {
            match value.kind() {
                K::IdentifierExpression => {
                    return matches!(plain_identifier(&value), Some("true" | "false"));
                }
                K::OperatorChain | K::ParenthesizedExpression | K::MlArgument => {
                    if value.kind() == K::ParenthesizedExpression && syntax::comma(&value) {
                        return false;
                    }
                    let Ok(inner) = single(&value) else {
                        return false;
                    };
                    value = inner;
                }
                _ => return false,
            }
        }
    }

    fn local_value(&mut self, env: &mut LexicalPorts, item: &Node, now: &mut Id) -> Option<()> {
        use super::super::super::children;
        let [header, body] = children(item, [K::BindingHeader, K::BindingBody]).ok()?;
        let pattern = one(&header, K::Pattern).ok()?;
        let rhs = single(&body).ok()?;
        self.local_parts(env, item, pattern, rhs, now)
    }

    fn local_parts(
        &mut self,
        env: &mut LexicalPorts,
        item: &Node,
        pattern: Node,
        rhs: Node,
        now: &mut Id,
    ) -> Option<()> {
        use super::super::super::{children, expressions::strip};
        let head = pattern.first_child();
        let plain = head
            .as_ref()
            .and_then(|h| bindings::plain_local(&pattern, h));
        let cell = plain.is_none() && head.as_ref().is_some_and(references::cell_identifier);
        // Reuse the direct operand cursors for both value restriction and
        // ordinary inference. CPS owns a separate retained application plan.
        let direct = if cell || self.d.retain_operands() {
            None
        } else {
            local::direct_chain(&rhs)
        };
        let bare = match direct.as_deref() {
            Some([head]) => Some(head.clone()),
            Some(_) => None,
            None => strip(&rhs).ok().and_then(|chain| single(&chain).ok()),
        };
        let id = self.scoped(env).ordered(*now, |s, r| {
            // A fresh cell stores the actual value. Its reads go through
            // the reference's center, not through a scheme on a name.
            if cell {
                return s.initializer(Some(&pattern), &rhs, r);
            }
            if !s.g.field_uses.is_empty()
                && let Some(head) = &bare
                && head.kind() == K::IdentifierExpression
                && let Ok(name) = identifier_text(head)
                && let Some(&field) = s.params.get(&name)
                && s.g.field_uses.contains_key(&field)
            {
                return Some(field);
            }
            if let Some((template, args)) = s.local_template(&rhs, direct.as_deref()) {
                let f = if args.len() == 0
                    && (plain.is_some()
                        || super::super::super::has_children(&pattern, [K::IdentifierPattern]))
                {
                    let port = template.capture_port(s.g);
                    if let Some(node) = &bare
                        && node.kind() == K::LambdaExpression
                        && let arity @ (1 | 2) = lambda::parameters(node).count()
                    {
                        let refs = s.d.body_reads.get(s.d.link, node);
                        let names = refs
                            .iter()
                            .filter(|t| bindings::local_name(t))
                            .map(|t| t.text());
                        s.g.captured_columns(node, port, arity, s.params, names);
                    }
                    port
                } else {
                    template.instantiate(s.g)
                };
                s.g.locals.insert(f, template);
                s.arguments(f, args, r)
            } else {
                // plain_local already ruled out a type annotation.
                s.initializer_with_chain(
                    plain.is_none().then_some(&pattern),
                    &rhs,
                    r,
                    direct.as_deref(),
                )
            }
        })?;
        // A dot is resolved after the body has emitted its calls. Keep
        // separate use sites until the receiver identifies the binder.
        if self.dots.last().is_some_and(|dot| {
            dot.result == id
                && dot.index.is_none()
                && match &dot.key {
                    Field::Name(name) => self.d.attached.projected_fields.contains(name),
                    Field::Index(_) => true,
                }
        }) {
            self.g
                .field_uses
                .entry(id)
                .or_insert_with(|| graph::FieldUses {
                    projection: self.dots.len() - 1,
                    reads: Vec::new(),
                });
        }
        self.g.bind_value(id);
        if plain.is_none()
            && let Some(head) = head.as_ref()
            && head.kind() == K::IdentifierPattern
            && spellings(&head.green()).next()?.0 == K::SigilIdentifier
        {
            self.reference_binding(env, head, id, now)?;
            return Some(());
        }
        if plain.is_none()
            && let Ok([head, ann]) =
                children(&pattern, [K::IdentifierPattern, K::PatternTypeAnnotation])
        {
            // §4.2. Retain the check even if the annotated
            // binding is discarded before the next statement.
            let ty = one(&ann, K::TypeExpression).ok()?;
            if annotation(&ty).is_some() || spellings(&head.green()).count() != 1 {
                return None;
            }
            let declared = self.ascribe_binding(&pattern, id, &ty)?;
            let name = identifier_text(&head).ok()?;
            if matches!(name.as_ref(), "true" | "false") {
                return None;
            }
            if name != "_" {
                env.insert(name, declared);
            }
            return Some(());
        }
        let id = self.g.alias(id);
        // §4.7. Only a bare [] or its alias can supply a new
        // center at each use. A call returning [] is expansive.
        if let Some(head) = bare
            && (head.kind() == K::ListExpression && head.first_child().is_none()
                || head.kind() == K::IdentifierExpression
                    && !self.g.general_empty.is_empty()
                    && identifier_text(&head)
                        .ok()
                        .and_then(|key| env.get(&key))
                        .is_some_and(|p| self.g.general_empty.contains(p)))
        {
            self.g.general_empty.insert(id);
        }
        let mut defaults = Vec::new();
        if let Some(name) = plain {
            // A direct local has no projection origin, nested aliases,
            // type ascription or deferred fallback. Keep the alias port.
            if matches!(name, "true" | "false") {
                return None;
            }
            if name != "_" {
                env.insert(name, id);
                if let Some(bindings) = &mut self.g.simple_value_bindings {
                    bindings.push((item.text_range(), id));
                }
            }
        } else {
            self.destructure(env, &pattern, id, *now, &mut defaults, None)?;
            if let Some(bindings) = &mut self.g.simple_value_bindings
                && let Ok(head) = one(&pattern, K::IdentifierPattern)
                && has_tokens(&head, [K::Identifier])
                && let Ok(name) = identifier(&head)
                && name != "_"
                && let Some(&bound) = env.get(&name)
            {
                bindings.push((item.text_range(), bound));
            }
        }
        members::binding(self.d, self.g, &pattern, env);
        self.local_values(&pattern, env);
        self.defaults(&defaults)?;
        Some(())
    }

    fn name(&mut self, name: &str, site: &Node, now: Id) -> Option<Id> {
        if let Some((marker, k)) = &self.marker
            && marker == site
        {
            return Some(*k);
        }
        if site.kind() != K::InfixOperatorUse && matches!(name, "true" | "false") {
            #[cfg(test)]
            events::bit(self.g, name == "true");
            return Some(self.g.literal(Bound::scalar(Base::Bool)));
        }
        if let Some(&p) = self.params.get(name) {
            return self.local_name(name, p, site, now);
        }
        let id = match self.resolve(name, site)? {
            Reference::Global(v) => self.global(v, Some(site))?,
            Reference::Port(f) => f,
        };
        self.read_global(site, id);
        Some(id)
    }

    fn local_name(&mut self, name: &str, p: Id, site: &Node, now: Id) -> Option<Id> {
        self.local_target(name, p, site, now, |_| 0)?.value()
    }

    fn local_target(
        &mut self,
        name: &str,
        p: Id,
        site: &Node,
        now: Id,
        prefix: impl FnOnce(&Graph) -> usize,
    ) -> Option<CallTarget> {
        self.g.mention(name, p);
        self.g.read_local(site);
        if let Some(local) = self.g.locals.get(&p).cloned() {
            let before = self.g.operators.len();
            let opened = local.instantiate_target(self.g, Some(site), prefix(self.g));
            // The slot numbering belongs to the complete closure. A
            // stored partial already carries a supplied value prefix.
            if local.lambda_value && local.applied == 0 {
                self.g.record_source_closure(site, site);
                self.g
                    .operator_call(before, site, arithmetic::Site::Lexical);
            }
            return Some(opened);
        }
        self.read_port(p, now).map(Into::into)
    }

    fn read_port(&mut self, p: Id, now: Id) -> Option<Id> {
        if self.g.field_uses.contains_key(&p) {
            let use_site = self.g.port();
            self.g.field_uses.get_mut(&p)?.reads.push(use_site);
            return Some(use_site);
        }
        if self.g.general_empty.contains(&p) {
            return Some(self.g.empty_literal());
        }
        if let Some(&r) = self.g.computations.get(&p) {
            self.g.include(r, now);
            return Some(self.g.forced_value(p));
        }
        #[cfg(test)]
        events::read(self.g, p);
        Some(self.g.reference(p))
    }

    fn read_global(&mut self, site: &Node, id: Id) {
        if self.g.has_casts()
            && site
                .next_sibling()
                .is_none_or(|next| next.kind() != K::PathTail)
            && let Ok(name) = identifier(site)
            && let Ok(Some((_, Some(key)))) = self.d.global_entry(self.position, &name, site)
        {
            self.g.read_global(key.to_owned(), site, id);
        }
    }

    // A value that another file can read has uses outside this one.
    fn declared_values(&mut self, item: &Node, pattern: &Node, ports: &LexicalPorts) {
        let Some(at) = self
            .position
            .and_then(|i| self.d.link.map(|link| link.at(i)))
        else {
            return;
        };
        self.g.name_values(pattern, ports, |name, _| {
            Some(ambiguity::Name::Global(at.binding_key(name)))
        });
        if exports::public(item) {
            for &port in ports.values() {
                self.g.settle(port);
            }
        }
    }

    fn local_values(&mut self, pattern: &Node, ports: &LexicalPorts) {
        self.g.name_values(pattern, ports, |_, head| {
            Some(ambiguity::Name::Local(head.clone()))
        });
    }

    fn global(&mut self, value: &Data, site: Option<&Node>) -> Option<Id> {
        self.global_target(value, site, 0)?.value()
    }

    fn global_target(
        &mut self,
        value: &Data,
        site: Option<&Node>,
        direct: usize,
    ) -> Option<CallTarget> {
        if matches!(value, Data::Function(f) if !f.params.is_empty())
            && let Some(site) = site
        {
            self.g.record_source_closure(site, site);
        }
        if let Some(scheme) = self.d.stored.binding(value) {
            return Some(scheme.instantiate_target(self.g, site, direct));
        }
        // Keep every arrow of a declared handler, including stages before
        // saturation. A reinstallation in the SCC is an ordinary back edge.
        if let Some(f) = value.row_definition() {
            return self.schedule.reference_target(
                self.g,
                self.locals,
                self.owner,
                f,
                site,
                direct,
            );
        }
        self.global_value(value, site).map(CallTarget::Value)
    }

    fn global_value(&mut self, value: &Data, site: Option<&Node>) -> Option<Id> {
        match value {
            Data::Parser(rule) => self.parser_plan(rule::Plan::Static(rule.clone()), site?),
            Data::Operation(id, owner, head) => {
                let (op, input, output) =
                    self.d.effects.catalog.strict_operation(*id, owner, head)?;
                self.operation_value(*id, op, input, output)
            }
            Data::Handler(spec, None) if !self.in_arm => {
                let h = self.d.effects.catalog.row_handler(spec)?;
                let grant = self.d.computation_grant(spec.argument_row.clone()?).ok()?;
                let value = self.g.port();
                let action = self.g.row();
                let latent = self.g.row();
                // A returned or stored handler still accepts a computation.
                // Keep that port on the arrow when it escapes this SCC.
                self.g.computations.insert(value, action);
                self.g.opened.insert(action, grant);
                let out = self.handle(h, action, value, latent, handler::Site::Function)?;
                Some(self.g.arrow(value, out, latent))
            }
            Data::Record(Some(name), fields) => {
                if let Some(key) = text::opaque(name) {
                    return Some(products::opaque(self.g, key, true));
                }
                if let Some(layout) = self.d.attached.layouts.get(name)
                    && self.d.attached.fold_item(name).is_none()
                {
                    let record = self.g.constant(&Data::Record(None, fields.clone()))?;
                    if layout.nested() {
                        return data_fields::construct(self.d, self.g, name, layout, record);
                    }
                    return self.g.projected_receiver(name, layout, record);
                }
                let (id, item) = self.d.attached.fold_item(name)?;
                let payload = match item {
                    attached::Item::Fixed(b) => self.g.literal(Bound::scalar(*b)),
                    attached::Item::Parameter(keys) => {
                        let payload = self.g.port();
                        for name in keys {
                            let lower = self.g.constant(fields.get(name)?)?;
                            self.g.flow(lower, payload);
                        }
                        payload
                    }
                };
                Some(self.g.fold_receiver(name, id, item, payload))
            }
            value => self.g.constant(value),
        }
    }

    fn ascribe_binding(&mut self, pattern: &Node, id: Id, ty: &Node) -> Option<Id> {
        if bindings::named_value_annotation(pattern).is_some()
            && let Some(cb) = self.d.stored_arrow(ty)
        {
            self.ascribe_binding_arrow(id, ty, cb)
        } else if let Some(contents) = self.d.local_reference_contents(ty) {
            let declared = self.g.port();
            let (center, _) = self.g.annotate_reference(declared);
            if let Some((contents, _)) = contents {
                annotate_value(self.d, self.g, center, &contents, true)?;
            }
            self.g.reference_checks.push(ty.clone());
            Some(self.check_ascription(id, declared, ty))
        } else {
            self.ascribe(id, ty)
        }
    }

    fn ascribe_binding_arrow(
        &mut self,
        value: Id,
        ty: &Node,
        cb: Check<StoredArrow>,
    ) -> Option<Id> {
        let cb = cb
            .map_err(|e| self.schedule.invalid = Some(self.d.locate(ty, e)))
            .ok()?;
        let declared = stored_arrow_port(self.d, self.g, cb)?;
        // Ordinary flow handles the contravariant input and covariant
        // result/latent row. The annotation supplies no operations.
        self.g.flow(value, declared);
        Some(declared)
    }

    fn ascribe(&mut self, value: Id, ty: &Node) -> Option<Id> {
        let declared = self.g.port();
        annotate_value(self.d, self.g, declared, ty, false)?;
        Some(self.check_ascription(value, declared, ty))
    }

    fn check_ascription(&mut self, value: Id, declared: Id, ty: &Node) -> Id {
        self.g.note_strict_binding_view(declared, ty);
        let checked = self.g.expected(value, declared);
        self.g.flow(checked, declared);
        declared
    }

    fn chain(&mut self, n: &Node, now: Id) -> Option<Id> {
        // Resolve names, arguments and effects on every pass. Avoid a
        // lookup and a permanently retained copy on the ordinary path.
        let retain = self.d.retain_operands();
        if !retain && let Some(read) = self.singleton_read(n) {
            return self.load_singleton(n, read, now);
        }
        if retain
            && let Some(chain) = self.d.chains.get(n)
            && let expression::Chain::Application { nodes, .. } = &*chain
        {
            return self.chain_parts(n, nodes, now, false);
        }
        let nodes: smallvec::SmallVec<[Node; 3]> = n.children().collect();
        if let [operand @ .., tail] = nodes.as_slice()
            && tail.kind() == K::WithBodyTail
        {
            use bindings::with_scope::Step;
            let plan = self
                .d
                .with_plan(self.position, tail, &|key| {
                    !self
                        .params
                        .get(key)
                        .is_some_and(|id| self.g.computations.contains_key(id))
                })
                .map_err(|e| self.schedule.invalid = Some(self.d.locate(tail, e)))
                .ok()?;
            let mut env = self.params.clone();
            let mut now = now;
            for step in &plan.steps {
                match step {
                    Step::Value(item) => self.local_value(&mut env, item, &mut now)?,
                    Step::Functions(group) => self.local_functions(&mut env, group)?,
                }
            }
            for key in plan.private() {
                if let Some(&value) = self.params.get(key) {
                    env.insert(key, value);
                } else {
                    env.remove(key);
                }
            }
            return self.scoped(&env).chain_parts(n, operand, now, false);
        }
        self.chain_parts(n, &nodes, now, retain)
    }

    fn chain_parts(&mut self, n: &Node, nodes: &[Node], now: Id, save: bool) -> Option<Id> {
        if let Some((_, end)) = expression::index_prefix(nodes) {
            let rhs = condition::parse_in(self.d.lib, self.d.link, end, n).ok()?;
            let value = self.group(rhs, now)?;
            self.g.require(value, Bound::scalar(Base::Int));
            return Some(self.g.literal(Bound::RANGE));
        }
        if let Some((operand, ty)) = expression::ascription(nodes).ok()? {
            let value = self.group(
                condition::parse_in(self.d.lib, self.d.link, operand, n).ok()?,
                now,
            )?;
            return self.ascribe(value, &ty);
        }
        if nodes.last().is_some_and(|t| t.kind() == K::AssignmentTail) {
            return self.reference_assignment(nodes, now);
        }
        if let Some(label) = labels::retry(n, nodes) {
            return self.params.get(&label).copied();
        }
        if let [op, rest @ ..] = nodes
            && op.kind() == K::PrefixOperatorUse
            && let Some(mark) = self.d.lib.escapes.operations.get(tokens(op).next()?.text())
        {
            if rest.first().and_then(labels::name).is_some() {
                return None;
            }
            let value = self.group(
                condition::parse_in(self.d.lib, self.d.link, rest, n).ok()?,
                now,
            )?;
            let key = (mark.parent, mark.op);
            let id = self.leave(key, value, now)?;
            if !n
                .last_child()
                .is_some_and(|tail| tail.kind() == K::WithBodyTail)
            {
                self.note_strict_exit(id, n, Some(key));
            }
            return Some(id);
        }
        // All operator roles, including unary signs without an infix,
        // must use the same grouping as the evaluator.
        if nodes
            .iter()
            .any(|n| matches!(n.kind(), K::InfixOperatorUse | K::PrefixOperatorUse))
        {
            return self.group(
                condition::parse_in(self.d.lib, self.d.link, nodes, n).ok()?,
                now,
            );
        }
        if save && !nodes.is_empty() {
            self.d.chains.operand(n, nodes);
        }
        self.operand(nodes, now)
    }

    fn lazy_argument(&mut self, f: Id, operand: Group<'_>, now: Id) -> Option<Id> {
        let input = self.g.port();
        self.g.require(input, Bound::UNIT);
        let latent = self.g.row();
        let output = self.group(operand, latent)?;
        let thunk = self.g.arrow(input, output, latent);
        Some(self.g.call(f, thunk, None, now))
    }

    fn group(&mut self, group: Group<'_>, now: Id) -> Option<Id> {
        match group {
            Group::Operand(nodes) => self.operand(nodes, now),
            Group::Projection(op, arg) => {
                let token = tokens(op).next()?;
                let name = token.text();
                if self.params.contains_key(name)
                    || self.d.global_at(self.position, name, op).ok()?.is_some()
                {
                    let f = self.name(name, op, now)?;
                    return self.application(f, now, *arg);
                }
                let method = self.d.lib.projections.get(name)?.clone();
                let action = self.g.row();
                let value = if let Group::Operand(nodes) = &*arg
                    && let Some((id, parts)) = self.d.effects.catalog.projected_error(nodes).ok()?
                {
                    self.error_value(id, &parts, action, op)?
                } else {
                    self.group(*arg, action)?
                };
                Some(self.project(op, Field::Name(method), action, value, now))
            }
            Group::Declared {
                op,
                lazy,
                left,
                right,
            } => {
                let f = self.name(tokens(op).next()?.text(), op, now)?;
                if lazy {
                    let f = self.lazy_argument(f, *left, now)?;
                    self.lazy_argument(f, *right, now)
                } else {
                    let f = self.application(f, now, *left)?;
                    self.application(f, now, *right)
                }
            }
            Group::Prelude(op, first, second) => {
                let (body, lazy) = self.d.lib.bodies.body(op)?;
                let mut f = {
                    let params = LexicalPorts::new();
                    let mut declaration = self.scoped(&params);
                    declaration.position = None;
                    declaration.in_arm = false;
                    declaration.expr(&body, now)?
                };
                for operand in [Some(first), second].into_iter().flatten() {
                    f = if lazy {
                        self.lazy_argument(f, *operand, now)?
                    } else {
                        self.application(f, now, *operand)?
                    };
                }
                Some(f)
            }
            Group::Negate(_, arg) => {
                if let Group::Operand([n]) = arg.as_ref()
                    && matches!(n.kind(), K::IntegerLiteral | K::FloatLiteral)
                {
                    return self.expr(n, now);
                }
                let value = self.group(*arg, now)?;
                self.g.require(value, Bound::scalar(Base::Float));
                Some(value)
            }
            Group::Not(arg) => {
                self.condition(now, |s, r| s.group(*arg, r))?;
                Some(self.g.literal(Bound::scalar(Base::Bool)))
            }
            Group::Binary(Infix::ShortCircuit { close_right, .. }, a, b) => {
                self.condition(now, |s, r| s.group(*a, r))?;
                if close_right {
                    self.condition(now, |s, r| s.group(*b, r))?;
                } else {
                    let bit = self.group(*b, now)?;
                    self.g.require(bit, Bound::scalar(Base::Bool));
                }
                Some(self.g.literal(Bound::scalar(Base::Bool)))
            }
            Group::Binary(Infix::Pipe, arg, callee) => {
                let f = self.group(*callee, now)?;
                self.application(f, now, *arg)
            }
            Group::Binary(Infix::Inclusive | Infix::HalfOpen, start, end) => {
                for endpoint in [*start, *end] {
                    let value = self.ordered_operand(endpoint, None, now)?;
                    self.g.require(value, Bound::scalar(Base::Int));
                }
                Some(self.g.literal(Bound::RANGE))
            }
            Group::Binary(op, left, right) if op.method().is_some() => {
                let site = right.start();
                let origin = right.first_node().clone();
                let a = self.ordered_operand(*left, Some(op), now)?;
                let b = self.ordered_operand(*right, Some(op), now)?;
                let out = self.infix_result(op, &origin, site, a, b, now)?;
                if op == Infix::Add
                    && self.d.may_use_any
                    && let Some(node) = origin.ancestors().find(|n| n.kind() == K::OperatorChain)
                {
                    self.g.list_constructions.push((node, out));
                }
                Some(out)
            }
            _ => None,
        }
    }

    fn infix_result(
        &mut self,
        op: Infix,
        origin: &Node,
        site: u32,
        a: Id,
        b: Id,
        now: Id,
    ) -> Option<Id> {
        // The prelude forwards these operators to the left operand.
        // Keep the lexical site until the nominal receiver settles.
        let node = self
            .d
            .methods
            .named(op.method()?)
            .any(|(owner, f)| {
                self.d.shapes.contains_key(owner) && f.visible_at(origin, &self.d.attached.bands)
            })
            .then(|| origin.clone());
        if let Some(node) = node {
            let result = self.g.port();
            self.g.pending_infix.push(graph::InfixCall {
                node,
                owner: self.owner,
                op,
                site,
                left: a,
                right: b,
                now,
                result,
            });
            Some(result)
        } else {
            let order =
                matches!(op, Infix::Less | Infix::Greater).then(|| graph::Comparison::Order {
                    site: Some(origin.clone()),
                    methods: None,
                });
            handler::operator(self.d, self.g, a, b, op, (origin, site), order)
        }
    }

    fn operand(&mut self, nodes: &[Node], now: Id) -> Option<Id> {
        // Check the whole operand before dots divide it into receiver arms.
        if let [head] = nodes
            && let Some(mark) = self.d.bare_return(self.position, head, |name| {
                self.params.contains_key(name)
                    || self.marker.as_ref().is_some_and(|(node, _)| node == head)
            })
        {
            let unit = self.g.literal(Bound::UNIT);
            return self.leave((mark.parent, mark.op), unit, now);
        }
        // Each dot delimits exactly its receiver. In r.run(x).stop the
        // invocation contributes to the second receiver, never the first.
        let dot = |n: &Node| n.kind() == K::FieldTail || syntax::structural_projection(n);
        let Some(first) = nodes.iter().position(dot) else {
            return self.apply(nodes, now);
        };
        let (head, tails) = nodes.split_at(first);
        let mut actions: smallvec::SmallVec<[Id; 2]> = tails[1..]
            .iter()
            .filter(|n| dot(n))
            .map(|_| self.g.row())
            .collect();
        let mut action = self.g.row();
        let mut parts = tails.iter().cloned().peekable();
        let catalog = &self.d.effects.catalog;
        let mut value = if !self.d.attached.sums.is_empty()
            && let Some(field) = parts.peek().filter(|n| n.kind() == K::FieldTail)
            && let Some((tag, args)) = self
                .d
                .derived_error(head, &identifier(field).unwrap_or_default())
        {
            self.closed_variant(tag, args, action)?
        } else if let Some((id, args)) = catalog.projected_error(head).ok()?
            && catalog.nullary(id)
            && effects::Catalog::error_args(&args).is_empty()
        {
            self.error_value(id, &args, action, &head[0])?
        } else {
            self.apply(head, action)?
        };
        while let Some(field) = parts.next() {
            let out = actions.pop().unwrap_or(now);
            let result = if syntax::structural_projection(&field) {
                self.projection_product(&field, action, value, out)?
            } else {
                let key = if let Some(index) = syntax::index(&field) {
                    Field::Index(index)
                } else {
                    Field::Name(identifier(&field).ok()?)
                };
                if let Some(query) = self.d.selections {
                    self.observe_field(query, &field, key, action, value, out)?
                } else {
                    self.read_field(&field, key, action, value, out)?
                }
            };
            let args = std::iter::from_fn(|| parts.next_if(|n| !dot(n)));
            value = self.arguments(result, args, out)?;
            action = out;
        }
        Some(value)
    }

    fn projection_product(
        &mut self,
        tail: &Node,
        receiver_row: Id,
        receiver: Id,
        now: Id,
    ) -> Option<Id> {
        let entries = syntax::projection_entries(tail).ok()?;
        // A strict let stores the receiver before any selector can run.
        // Each member uses the same value and an empty receiver row.
        self.g.stage(
            now,
            receiver_row,
            self.d.junction.as_ref().map(|f| f.offers),
        );
        let mut fields = Product::new();
        for (index, entry) in entries.into_iter().enumerate() {
            let value = self.ordered(now, |source, row| {
                let empty = source.g.row();
                let selected =
                    source.project(&entry.site, Field::Name(entry.member), empty, receiver, row);
                source.arguments(selected, entry.call.into_iter(), row)
            })?;
            let key = entry.label.map_or(Field::Index(index), Field::Name);
            fields.entry(key).or_insert(value);
        }
        if fields.is_empty() && tail.kind() == K::ProjectionTupleTail {
            return Some(self.g.literal(Bound::UNIT));
        }
        let product = self.g.port();
        self.g.product(product, fields, true);
        Some(product)
    }

    fn project(&mut self, field: &Node, key: Field, action: Id, value: Id, now: Id) -> Id {
        self.g.representation_site(value, field);
        let result = self.g.port();
        self.g.await_method(result);
        self.dots.push(handler::Dot {
            owner: self.owner,
            site: (self.owner, field.text_range().start().into()),
            node: field.clone(),
            key,
            index: None,
            in_arm: self.in_arm,
            action,
            value,
            now,
            result,
        });
        result
    }

    fn argument(&mut self, f: CallTarget, tail: &Node, now: Id) -> Option<CallTarget> {
        if tail.kind() == K::MlArgument
            && !self.d.retain_operands()
            && let Some(read) = self.singleton_read(tail)
        {
            let value = self.load_singleton(tail, read, now)?;
            let result = self.g.call_stage_from_source(f, value, None, now, tail);
            self.g.singleton_input(f, tail);
            self.g.call_site(f, value, tail);
            return Some(result);
        }
        let node = single(tail).ok()?;
        let (value, row) = self.actual_computation(&node, now)?;
        let input = self.g.constructor_argument(f, value, &node);
        let result = self.g.call_stage_from_source(f, input, row, now, tail);
        self.g.argument_site(f, &node);
        self.g.call_site(f, value, tail);
        Some(result)
    }

    fn application(&mut self, f: Id, now: Id, argument: Group<'_>) -> Option<Id> {
        let (x, arg) = self.operand_computation(argument, now)?;
        Some(self.g.call(f, x, arg, now))
    }

    fn computation(
        &mut self,
        argument: impl FnOnce(&mut Self, Id) -> Option<Id>,
    ) -> Option<(Id, Option<Id>)> {
        let before = self.g.emissions();
        let pending = self.dots.len();
        let calls = self.g.pending_calls.len();
        let infix = self.g.pending_infix.len();
        let row = self.g.row();
        let x = argument(self, row)?;
        let arg = self.g.argument(
            row,
            before,
            self.dots.len() != pending
                || self.g.pending_calls.len() != calls
                || self.g.pending_infix.len() != infix,
        );
        Some((x, arg))
    }

    fn global_call(
        &mut self,
        value: &Data,
        head: &Node,
        mut parts: impl ExactSizeIterator<Item = Node> + Clone,
        now: Id,
    ) -> Option<Id> {
        if parts.len() == 1
            && let Data::Handler(spec, None) = value
            && spec.definition.is_none()
        {
            let arg = parts.next()?;
            if !matches!(
                arg.kind(),
                K::CallTail | K::MlArgument | K::ColonApplicationTail
            ) {
                return None;
            }
            let action = self.g.row();
            let value = self.expr(&single(&arg).ok()?, action)?;
            if self.in_arm {
                let frame = self.schedule.reentry.as_ref()?;
                if !Rc::ptr_eq(spec, &frame.origin) {
                    return None;
                }
                self.g.flow(value, frame.value);
                self.g.include(action, frame.action);
                self.g.include(frame.latent, now);
                return Some(frame.result);
            }
            let h = self.d.effects.catalog.row_handler(spec)?;
            return self.handle(h, action, value, now, handler::Site::Named);
        }
        let before = self.g.operators.len();
        let mut parts = parts.peekable();
        let direct = if matches!(value, Data::Function(_)) {
            self.g.consumed_prefix(&mut parts)
        } else {
            0
        };
        if direct > 0
            && direct == parts.len()
            && parts.peek().is_some_and(symbolic::closed_candidate)
            && let Some(result) = self.closed_call(value, head, parts.clone())
        {
            return Some(result);
        }
        let Some(f) = self.global_target(value, Some(head), direct) else {
            // The outer function may have no open signature.
            // Its actuals still constrain stored bindings. Keep
            // those obligations without inferring a result for the call.
            if self.schedule.ids.is_empty()
                && self.schedule.waiting
                && (self.d.stored.active() || self.schedule.members_only)
            {
                for part in parts {
                    match part.kind() {
                        K::CallTail => {
                            for (_, arg) in apply::Arguments::read(&part).ok()?.items {
                                self.computation(|s, r| s.actual(&arg, r))?;
                            }
                        }
                        K::MlArgument | K::ColonApplicationTail => {
                            self.computation(|s, r| s.actual(&single(&part).ok()?, r))?;
                        }
                        _ => break,
                    }
                }
                // Keep checking the rest of the block in an editor probe.
                // No type or effect information is assumed for this result.
                if self.schedule.members_only {
                    return Some(self.g.port());
                }
            }
            return None;
        };
        if let CallTarget::Value(id) = f {
            self.read_global(head, id);
        }
        // Report the argument's demands before the consuming call's
        // demands, just as for an inline operator. The dependency pass
        // still places associated results before their uses.
        let opened = self.g.operators.len() - before;
        if opened != 0 && matches!(value, Data::Function(_)) {
            self.g.operator_call(before, head, arithmetic::Site::Call);
        }
        let result = if self.g.source_closures_enabled()
            && self.d.casts.is_empty()
            && matches!(value, Data::Function(def) if !def.params.is_empty() && def.params.iter().all(|param| {
                matches!(param, Param::Pattern { node, computation: false, optional_record: false, .. }
                    if one(node, K::IdentifierPattern).ok().as_ref().and_then(plain_identifier).is_some())
            }))
            && let Some(prefix) = self.d.remaining_prefix(value)
            && prefix.application(1, true) == crate::inference::Instantiation::Fresh
            && parts.len() != 0
        {
            let parts: Vec<_> = parts.collect();
            let scope = bindings::values::Values {
                driver: self.d,
                position: self.position,
                // An identifier can hide an earlier computation. Keep
                // this evidence to directly supplied values, not known
                // arrow shapes or the result of another call.
                is_bound: &|_| false,
                named: &|_, _| None,
            };
            let strict_arguments = parts.iter().all(|tail| {
                let strict = |arg: &Node| {
                    Self::strict_source_value(arg, &|name| matches!(name, "true" | "false"))
                };
                match tail.kind() {
                    K::MlArgument | K::ColonApplicationTail => {
                        single(tail).is_ok_and(|arg| strict(&arg))
                    }
                    K::CallTail => apply::Arguments::read(tail).is_ok_and(|args| {
                        args.named_end == 0
                            && args
                                .items
                                .iter()
                                .all(|(name, arg)| name.is_none() && strict(arg))
                    }),
                    _ => false,
                }
            });
            let partial = strict_arguments
                && scope.apply(prefix, 0, &parts) == Some(crate::inference::Instantiation::Fresh);
            // The witness applies only to this complete source expression
            // (not a shared head or an operand under an omitted `with`).
            let occurrence = head.parent().filter(|chain| {
                chain.kind() == K::OperatorChain
                    && chain.children().next().as_ref() == Some(head)
                    && chain.children().skip(1).eq(parts.iter().cloned())
            });
            let result = self.target_arguments(f, parts.into_iter(), now)?;
            if partial && let Some(occurrence) = occurrence {
                self.g.record_source_closure(&occurrence, &occurrence);
            }
            result
        } else {
            self.target_arguments(f, parts, now)?
        };
        if opened != 0 {
            self.g.operators[before..].rotate_left(opened);
        }
        Some(result)
    }

    fn linked_shape_call(
        &mut self,
        name: &str,
        parts: impl Iterator<Item = Node>,
        head: &Node,
        now: Id,
    ) -> Option<Id> {
        let layout = self.d.attached.layouts.get(name)?;
        let args = parts.collect::<Vec<_>>();
        let mut rest = args.as_slice();
        let receiver = self.shape_call(name, layout, &mut rest, head, now)?;
        self.arguments(receiver, rest.iter().cloned(), now)
    }

    fn reference_call(&mut self, mut parts: impl Iterator<Item = Node>, now: Id) -> Option<Id> {
        let arg = parts.next()?;
        let value = self.actual(&single(&arg).ok()?, now)?;
        let reference = self.g.reference_constructor(value);
        self.arguments(reference, parts, now)
    }

    fn apply(&mut self, nodes: &[Node], now: Id) -> Option<Id> {
        let (head, rest) = nodes.split_first()?;
        if head.kind() == K::SymbolExpression {
            return self.construct_symbol(head, rest, now);
        }
        if let Some(editor::Members::Argument { site, choices, .. }) = self.d.selections
            && site == head
            && rest.is_empty()
        {
            return Some(self.argument_hole(choices));
        }
        let mut parts = rest.iter().cloned().peekable();
        if head.kind() == K::NullfixOperatorUse {
            let name = identifier(head).ok()?;
            if self.params.contains_key(&name)
                || self.d.global_at(self.position, &name, head).ok()?.is_some()
            {
                let f = self.name(&name, head, now)?;
                return self.arguments(f, parts, now);
            }
            if parts.len() != 0 {
                return None;
            }
            let (_, op) = self.d.loops.as_ref()?.operation(&name)?;
            self.g.emit(op.clone(), now);
            return Some(self.g.literal(Bound::default()));
        }
        let plain = (head.kind() == K::IdentifierExpression)
            .then(|| plain_identifier(head))
            .flatten();
        let single_name = head.kind() == K::IdentifierExpression
            && (plain.is_some() || spellings(&head.green()).count() == 1);
        if single_name {
            let path = rest.first().is_some_and(|p| p.kind() == K::PathTail);
            if !path && plain.is_none() && tokens(head).next()?.kind() == K::SigilIdentifier {
                let value = self.expr(head, now)?;
                return self.arguments(value, parts, now);
            }
            let owned;
            let name = if let Some(name) = plain {
                name
            } else {
                owned = identifier(head).ok()?;
                &owned
            };
            if path {
                let n = rest.iter().take_while(|p| p.kind() == K::PathTail).count();
                if let Some(key) = self
                    .d
                    .linked_path_key(self.position, name, head, &rest[..n])
                    .map_err(|e| {
                        self.schedule.invalid = Some(self.d.locate(head, e));
                    })
                    .ok()?
                {
                    let parts = rest[n..].iter().cloned();
                    if key == super::super::super::prelude::REFERENCE_KEY {
                        return self.reference_call(parts, now);
                    }
                    if let Some(owner) = self.d.link.and_then(|link| link.structure(&key)) {
                        return self.linked_shape_call(owner, parts, head, now);
                    }
                    if let Some(s) = self.d.stored.values.get(&key) {
                        let f = s.instantiate_at(self.g, Some(head));
                        return self.arguments(f, parts, now);
                    }
                    return self.global_call(self.d.linked_value(&key)?, head, parts, now);
                }
            } else if !matches!(name, "true" | "false")
                && self.marker.as_ref().is_none_or(|(m, _)| m != head)
            {
                // The head is already decoded. Keep the expression sites and
                // instantiate each read, but reuse the lexical lookup.
                if let Some(&p) = self.params.get(name) {
                    let f = self.expr_with(head, |source| {
                        source.local_target(name, p, head, now, |g| g.consumed_prefix(&mut parts))
                    })?;
                    return self.target_arguments(f, parts, now);
                }
                if let Some(link) = self.d.link
                    && link.imports_reference(self.position, name, head).ok()?
                {
                    return self.reference_call(parts, now);
                }
                if let Some(owner) = self.d.local_constructor(self.position, name, head).ok()? {
                    return self.linked_shape_call(owner, parts, head, now);
                }
                if let Some(mark) = self.d.lib.escapes.handlers.get(name)
                    && self.d.global_at(self.position, name, head).ok()?.is_none()
                {
                    return self.sub((mark.parent, mark.op), parts, now);
                }
                if name == "ref"
                    && self.d.lib.standard_entry
                    && !self.d.shapes.contains_key(name)
                    && self.d.global_at(self.position, name, head).ok()?.is_none()
                {
                    return self.reference_call(parts, now);
                }
                if let Some(layout) = self.d.attached.layouts.get(name)
                    && self.d.attached.fold_item(name).is_none()
                    && matches!(self.d.global_at(self.position, name, head), Ok(None))
                {
                    let mut rest = rest;
                    let receiver = self.shape_call(name, layout, &mut rest, head, now)?;
                    return self.arguments(receiver, rest.iter().cloned(), now);
                }
                if let Some((id, item)) = self.d.attached.fold_item(name)
                    && matches!(self.d.global_at(self.position, name, head), Ok(None))
                {
                    let arg = parts.next()?;
                    if !matches!(
                        arg.kind(),
                        K::MlArgument | K::CallTail | K::ColonApplicationTail
                    ) {
                        return None;
                    }
                    let value = self.actual(&single(&arg).ok()?, now)?;
                    let payload = match item {
                        attached::Item::Fixed(b) => self.g.literal(Bound::scalar(*b)),
                        attached::Item::Parameter(keys) => {
                            let out = self.g.port();
                            for name in keys {
                                let lower = self.g.port();
                                self.g.require_field(value, name.clone(), lower);
                                self.g.flow(lower, out);
                            }
                            out
                        }
                    };
                    let receiver = self.g.fold_receiver(name, id, item, payload);
                    return self.arguments(receiver, parts, now);
                }
                if !self.d.attached.variants.is_empty()
                    && self.d.types_at(head).opens_constructor(name)
                    && matches!(self.d.global_at(self.position, name, head), Ok(None))
                    && let Ok(Some(key)) = self.d.types_at(head).resolve(head, None)
                    && self.d.attached.variants.contains_key(&Tag::Enum(key))
                {
                    return self.closed_variant(Tag::Enum(key), parts.collect(), now);
                }
                return match self.resolve(name, head)? {
                    Reference::Global(value) => self.global_call(value, head, parts, now),
                    Reference::Port(f) => {
                        self.read_global(head, f);
                        self.arguments(f, parts, now)
                    }
                };
            }
        }

        let f = if let Some(path) = parts.next_if(|p| p.kind() == K::PathTail) {
            if head.kind() != K::IdentifierExpression {
                return None;
            }
            let root = identifier(head).ok()?;
            let first_tail = path.clone();
            let tails = std::iter::from_fn(|| parts.next_if(|p| p.kind() == K::PathTail));
            let (owner, path) = linked::member(root, path, tails).ok()?;
            let name = identifier(&path).ok()?;
            if let Some(sig) =
                self.d
                    .attached
                    .results
                    .member(&owner, &name, head, &self.d.attached.bands)
            {
                let root = self.result_member(sig, head)?;
                return self.arguments(root, parts, now);
            }
            if self.d.lib.reference_export(&owner, &name) {
                return self.reference_call(parts, now);
            }
            if owner == "float" && name == "pi" {
                let pi = self.g.literal(Bound::scalar(Base::Float));
                return self.arguments(pi, parts, now);
            }
            if owner == "builtin" && name == "abort" {
                // §4.6. The message is evaluated normally, the primitive
                // itself has the closed signature str -> never.
                let message = self.g.port();
                self.g.require(message, Bound::scalar(Base::Str));
                let result = self.g.literal(Bound::NEVER);
                let row = self.g.row();
                let direct = self.g.direct_call(parts.peek());
                let callee = self.g.builtin_head(message, result, row, direct);
                return self.target_arguments(callee, parts, now);
            }
            if owner == "builtin" && name == "list_view_raw" {
                let types = &self.d.types;
                let owner = types.owner(lists::VIEW)?;
                let center = self.g.port();
                let input = self.g.list(center, false);
                let out = self
                    .g
                    .enumeration(owner, types.enum_name(owner), &[center], true);
                let row = self.g.row();
                let direct = self.g.direct_call(parts.peek());
                let callee = self.g.builtin_head(input, out, row, direct);
                return self.target_arguments(callee, parts, now);
            }
            if owner == "builtin" && name == "defer_text" {
                let unit = self.g.literal(Bound::UNIT);
                let text = self.g.literal(Bound::scalar(Base::Str));
                let effects = self.g.row();
                let build = self.g.arrow(unit, text, effects);
                let id = self.g.literal(Bound::scalar(Base::Int));
                let row = self.g.row();
                let direct = self.g.direct_call(parts.peek());
                let callee = self.g.builtin_head(build, id, row, direct);
                return self.target_arguments(callee, parts, now);
            }
            if owner == "builtin" && name == "length" {
                let center = self.g.port();
                let input = self.g.list(center, false);
                let size = self.g.literal(Bound::scalar(Base::Int));
                let row = self.g.row();
                let direct = self.g.direct_call(parts.peek());
                let callee = self.g.builtin_head(input, size, row, direct);
                return self.target_arguments(callee, parts, now);
            }
            if owner == "builtin"
                && let Some((owner, parse)) = self.d.json_primitive(&name, head)
            {
                let text = self.g.literal(Bound::scalar(Base::Str));
                let error = self.g.literal(Bound::scalar(Base::Str));
                let value = self
                    .g
                    .enumeration(owner, self.d.types.enum_name(owner), &[], parse);
                let (input, output) = if parse { (text, value) } else { (value, text) };
                let result = self.d.lib.exports.owner("result")?;
                let out = self.g.enumeration(result, "result", &[output, error], true);
                let row = self.g.row();
                let direct = self.g.direct_call(parts.peek());
                let callee = self.g.builtin_head(input, out, row, direct);
                return self.target_arguments(callee, parts, now);
            }
            if owner == "builtin"
                && let Some(op) = self.d.resolve_primitive(&name, head)
            {
                let direct = self.g.consumed_prefix(&mut parts);
                let callee = self.g.primitive(op, direct);
                return self.target_arguments(callee, parts, now);
            }
            if let Some(key) = self.d.library_structure(&owner, &name, head) {
                let layout = self.d.attached.layouts.get(&key)?;
                let arg = parts.next()?;
                if !matches!(
                    arg.kind(),
                    K::MlArgument | K::CallTail | K::ColonApplicationTail
                ) {
                    return None;
                }
                let record = self.actual(&single(&arg).ok()?, now)?;
                if layout.arrows {
                    self.g.field_checks.push(arg);
                }
                let receiver = if layout.arity == 0
                    && !layout.arrows
                    && (text::opaque(&key).is_some() || layout.fields.is_none())
                {
                    products::construct_closed(self.d, self.g, &key, record)?
                } else if layout.nested() {
                    data_fields::construct(self.d, self.g, &key, layout, record)?
                } else {
                    self.g.projected_receiver(&key, layout, record)?
                };
                return self.arguments(receiver, parts, now);
            }
            if let Some(scheme) = self
                .d
                .interfaces
                .as_ref()
                .and_then(|all| all.get(owner.as_str()))
                .and_then(|ts| ts.functions.get(&name))
            {
                let direct = self.g.consumed_prefix(&mut parts);
                let callee = scheme.instantiate_target(self.g, None, direct);
                return self.target_arguments(callee, parts, now);
            }
            if let Some(value) = self.d.qualified(&owner, &name, head) {
                return self.global_call(value, head, parts, now);
            }
            if let Some(id) = self.d.types_at(head).owner(&owner)
                && !self
                    .d
                    .effects
                    .catalog
                    .reference_operation(&owner, &name, head)
            {
                let Some(key) = self.d.types.constructor(id, &name) else {
                    // Match qualified_head's diagnostic, not the final
                    // path segment. Leave existing graph fallback for
                    // higher-priority members and the built-in result.
                    if matches!(self.d.types_at(head).family(&owner, head), Ok(Some(resolved)) if resolved == id)
                        && !(owner == "result" && matches!(name.as_str(), "ok" | "err"))
                        && self.d.effects.catalog.method(&owner, &name, head).is_none()
                        && self.d.effects.catalog.helper(&owner, &name, head).is_none()
                    {
                        let issue = error(&first_tail, Cause::Unknown(name));
                        self.schedule.invalid = Some(self.d.locate(&first_tail, issue));
                    }
                    return None;
                };
                if self.d.attached.variants.contains_key(&Tag::Enum(key)) {
                    return self.closed_variant(Tag::Enum(key), parts.collect(), now);
                }
                let ctor = self.constructor(key)?;
                return self.arguments(ctor, parts, now);
            }
            if let Some(method) = self.d.effects.catalog.method(&owner, &name, head) {
                return self.global_call(&method, head, parts, now);
            }
            let catalog = &self.d.effects.catalog;
            if let Some(handler) = catalog.error_handler(&owner, &name, head) {
                let callee = self.error_helper(handler)?;
                return self.arguments(callee, parts, now);
            }
            // Preserve the catalogue's missing-member and ambiguity
            // diagnostics even if no call specializes this function.
            // An unrelated namespace keeps the existing escape fallback.
            let Some(id) = catalog
                .operation(&owner, &name, head)
                .map_err(|e| self.schedule.invalid = Some(self.d.locate(head, e)))
                .ok()?
            else {
                // A definition component always includes its own header in
                // locals. Standalone initializers and expressions have no
                // component headers; their direct value checker already
                // diagnoses a bad qualifier and retains its original span.
                if !self.locals.is_empty()
                    && let Some(issue) = self.d.alias_only_qualifier(&owner, head)
                {
                    self.schedule.invalid = Some(self.d.locate(head, issue));
                    return None;
                }
                return self.escape_path(&owner, &name, parts, now);
            };
            let (op, input, output) = catalog.strict_operation(id, &owner, head)?;
            let x = match parts.next() {
                Some(arg) if arg.kind() == K::CallTail && arg.first_child().is_none() => {
                    #[cfg(test)]
                    events::unit(self.g);
                    self.g.literal(Bound::UNIT)
                }
                Some(arg)
                    if matches!(
                        arg.kind(),
                        K::MlArgument | K::CallTail | K::ColonApplicationTail
                    ) =>
                {
                    self.actual(&single(&arg).ok()?, now)?
                }
                None if catalog.monomorphic_unit_value(id) => {
                    return self.operation_value(id, op, input, output);
                }
                None if input == Payload::Scalar(Bound::UNIT) && catalog.is_error_variant(id) => {
                    self.g.literal(Bound::UNIT)
                }
                _ => return None,
            };
            let mut callbacks = products::Callbacks::default();
            if let Payload::Packet(slot) = input {
                callbacks.demand(self.d, self.g, slot, x)?;
            } else if !matches!(input, Payload::Local(_) | Payload::Parameter(_)) {
                self.require_payload(x, input)?;
            }
            if matches!(input, Payload::Local(_)) {
                self.g.sent.push(x);
            }
            // §5.1. The caller chooses an independent instance at each
            // send. A matching reply is the original frozen value. A
            // local result without a producer cannot be resumed.
            let reply = match output {
                Payload::Local(_) if input == output => x,
                Payload::Local(_) => self.g.literal(Bound::NEVER),
                Payload::Parameter(_) => self.g.port(),
                _ => self.payload_port(output, true)?,
            };
            if let Some(family) = catalog.row_family(id) {
                self.g.exchange(
                    now,
                    Exchange {
                        family,
                        key: (op.parent, op.op),
                        action: None,
                        consumed: false,
                        callbacks: callbacks.latent.into(),
                        payload: input.position().map(|i| (i, x)),
                        reply: output.position().map(|i| (i, reply)),
                    },
                );
            }
            #[cfg(test)]
            events::send(self.g, head, &op, input, output);
            self.emit_operation(id, op, now);
            reply
        } else {
            self.expr(head, now)?
        };
        self.arguments(f, parts, now)
    }

    fn emit_operation(&mut self, id: usize, op: Operation, row: Id) {
        self.g.emit(op, row);
        // All declared possibilities belong to the same computation stage.
        // They are row seeds only: there is no send for an added key.
        for extra in self.d.effects.catalog.return_row(id) {
            self.g.emit(extra.clone(), row);
        }
    }

    fn operation_value(
        &mut self,
        id: usize,
        op: Operation,
        input: Payload,
        output: Payload,
    ) -> Option<Id> {
        let input = self.payload_port(input, false)?;
        let output = self.payload_port(output, true)?;
        let latent = self.g.row();
        self.emit_operation(id, op, latent);
        Some(self.g.arrow(input, output, latent))
    }

    fn target_arguments(
        &mut self,
        f: CallTarget,
        mut parts: impl Iterator<Item = Node>,
        now: Id,
    ) -> Option<Id> {
        let mut target = f;
        while let CallTarget::Direct(_) = target {
            let first = parts.next()?;
            target = match first.kind() {
                K::MlArgument | K::ColonApplicationTail => self.argument(target, &first, now)?,
                K::CallTail => self.c_call(target, &first, now)?.into(),
                _ => unreachable!("only positional function heads are opened directly"),
            };
        }
        self.arguments(target.expect_value(), parts, now)
    }

    fn arguments(&mut self, mut f: Id, parts: impl Iterator<Item = Node>, now: Id) -> Option<Id> {
        for arg in parts {
            match arg.kind() {
                K::SuffixOperatorUse if matches!(tokens(&arg).next()?.text(), ".." | "<..") => {
                    self.g.require(f, Bound::scalar(Base::Int));
                    f = self.g.literal(Bound::RANGE);
                }
                K::MlArgument | K::ColonApplicationTail => {
                    f = self.argument(f.into(), &arg, now)?.expect_value();
                }
                K::CallTail => f = self.c_call(f.into(), &arg, now)?,
                K::IndexTail => {
                    let key = single(&one(&arg, K::IndexItem).ok()?).ok()?;
                    let out = self.g.port();
                    let key = self.computation(|source, row| source.expr(&key, row))?;
                    self.dots.push(handler::Dot {
                        owner: self.owner,
                        site: (self.owner, arg.text_range().start().into()),
                        node: arg,
                        key: Field::Name("index".into()),
                        index: Some(key),
                        in_arm: self.in_arm,
                        action: now,
                        value: f,
                        now,
                        result: out,
                    });
                    f = out;
                }
                _ => return None,
            }
        }
        Some(f)
    }
}
