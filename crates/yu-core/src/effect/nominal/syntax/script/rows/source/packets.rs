//! §5.1–5.2. A send must supply the declared fields. The handler
//! sees exactly those fields, in the declaration's order, even if no
//! request reaches it. See Fresh.Effect.Packet and ScriptRows.Clauses.
use super::super::super::super::branch::decision::pattern::{Pattern, alternatives, ungroup};
use super::super::super::patterns::{Constructor, Missing, Optional};
use super::*;

type Bindings = std::collections::HashSet<String>;

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Mode {
    Operation,
    Sole,
    Collective,
}

pub(super) struct Frame {
    pub scope: HashMap<String, Id>,
    bound: Bindings,
    now: Id,
    position: Option<usize>,
    mode: Mode,
    packet_may_miss: bool,
    pub impossible: bool,
    pub check_missed_record: bool,
    pub optional: Optional,
    pub open: Vec<(Id, Field, u32)>,
}

impl Frame {
    pub fn new(scope: HashMap<String, Id>, now: Id, position: Option<usize>, mode: Mode) -> Self {
        Self {
            scope,
            bound: Bindings::new(),
            now,
            position,
            mode,
            packet_may_miss: false,
            impossible: false,
            check_missed_record: false,
            optional: Vec::new(),
            open: Vec::new(),
        }
    }

    pub fn bound(&self, name: &str) -> bool {
        self.bound.contains(name)
    }
}

pub(super) fn string_pattern(pat: &Node) -> bool {
    pat.first_child().is_some_and(|head| {
        matches!(
            head.kind(),
            K::StringLiteral | K::RuleLiteral | K::RuleExpression
        )
    })
}

impl Source<'_, '_> {
    // The sender and k must supply the declared types. The arm and
    // the operation result may rely on them even with no concrete use.
    pub(super) fn payload_port(&mut self, ty: Payload, provided: bool) -> Option<Id> {
        if matches!(ty, Payload::Record(_) | Payload::Enum(_)) {
            products::endpoint(self.d, self.g, ty, provided)
        } else if matches!(
            ty,
            Payload::IoResult(_)
                | Payload::IoPair(_)
                | Payload::NetResult(_)
                | Payload::SystemResult(..)
        ) {
            let name = if let Payload::SystemResult(op, _) = ty {
                op.error()
            } else if matches!(ty, Payload::NetResult(_)) {
                "std::io::net::net_err"
            } else {
                "std::io::file::io_err"
            };
            let parent = self.d.effects.catalog.error_parent(name)?;
            let owner = self.d.lib.exports.owner("result")?;
            let ok = if let Payload::SystemResult(op, layout) = ty {
                use crate::recursive::branch::handlers::SystemOp;
                match op {
                    SystemOp::Process => products::nominal(self.d, self.g, layout?, provided)?,
                    SystemOp::Environment => {
                        let text = products::leaf(
                            self.g,
                            Payload::Scalar(Bound::scalar(Base::Str)),
                            provided,
                        )?;
                        let option = self.d.lib.exports.owner("opt")?;
                        self.g.enumeration(option, "opt", &[text], provided)
                    }
                }
            } else if let Payload::NetResult(layout) = ty {
                match layout {
                    Some(id) => products::nominal(self.d, self.g, id, provided)?,
                    None => products::leaf(self.g, Payload::Scalar(Bound::UNIT), provided)?,
                }
            } else if let Payload::IoResult(ok) = ty {
                products::leaf(self.g, Payload::Scalar(ok), provided)?
            } else {
                let id = self.g.port();
                let mut fields = Product::new();
                let Payload::IoPair(position) = ty else {
                    return None;
                };
                for (i, bound) in [Bound::scalar(Base::Str), position].into_iter().enumerate() {
                    fields.insert(
                        Field::Index(i),
                        products::leaf(self.g, Payload::Scalar(bound), provided)?,
                    );
                }
                self.g.product(id, fields, provided);
                id
            };
            let item = self.g.port();
            let err = self.g.variant(
                Head {
                    owner: Nominal::Error {
                        parent,
                        unary: false,
                    },
                    name: name.into(),
                    layout: None,
                },
                item,
                provided,
            );
            Some(self.g.enumeration(owner, "result", &[ok, err], provided))
        } else if let Payload::Packet(op) | Payload::Reply(op) = ty {
            let catalog = &self.d.effects.catalog;
            let shape = if matches!(ty, Payload::Reply(_)) {
                catalog.reply_signature(op)?
            } else {
                catalog.signature(op)
            };
            let record = self.g.port();
            products::shape(self.d, self.g, record, shape, provided)?;
            Some(record)
        } else {
            products::leaf(self.g, ty, provided)
        }
    }

    pub(super) fn require_payload(&mut self, actual: Id, ty: Payload) -> Option<()> {
        if let Payload::Scalar(bound) = ty {
            self.g.require(actual, bound);
        } else {
            let demand = self.payload_port(ty, false)?;
            self.g.flow(actual, demand);
        }
        Some(())
    }

    // A packet has a declared shape. A scrutinee with unknown shape
    // instead receives a demand. The coverage check determines
    // which open fields must be present after considering all arms.
    pub(super) fn payload_part(&mut self, pat: &Node, id: Id, frame: &mut Frame) -> Option<bool> {
        let total = self.part(pat, id, id, frame)?;
        if total
            || frame.mode != Mode::Operation
            || frame.packet_may_miss
            || frame.impossible
            || frame.optional.is_empty()
            || !frame.open.is_empty()
        {
            return Some(total);
        }
        // §5.2. One operation arm must suffice on the declared
        // packet, including its own replacements. Never add a demand
        // for a missing field or combine two clauses for this proof.
        let mut proof = super::super::super::patterns::Candidates::default();
        proof.add(pat, std::mem::take(&mut frame.optional), false);
        Some(proof.check(self.d, pat).is_ok())
    }

    pub(super) fn list_parts(
        &mut self,
        plan: &lists::pattern::Plan,
        value: Id,
        demand: Id,
        item: Id,
        frame: &mut Frame,
    ) -> Option<bool> {
        use lists::pattern::Projection;
        let mut total = true;
        for (projection, node) in &plan.parts {
            let id = match projection {
                Projection::Whole => value,
                Projection::Rest | Projection::Half(_) => demand,
                Projection::Front(_) | Projection::Back(_) => item,
            };
            total &= self.payload_part(node, id, frame)?;
        }
        // An alias of the entire value retains the original input,
        // including any more specific array representation.
        for (alias, site) in &plan.aliases {
            self.bind_payload(frame, alias.clone(), value, site)?;
        }
        Some(total)
    }

    // Only immediate value arms of an ordinary case opt in, not
    // constructor fields inside another pattern or operation packets.
    pub(super) fn case_part(&mut self, pat: &Node, id: Id, frame: &mut Frame) -> Option<bool> {
        frame.check_missed_record = self.g.closed_product(id)
            && !self.g.opened_products.contains_key(&id)
            && one(&ungroup(pat), K::RecordPattern).is_ok();
        self.part_with_case_annotation(pat, id, id, frame, true)
    }

    // An arity error in a declared pattern is independent of the caller.
    pub(super) fn constructor_pattern(&mut self, pat: &Node) -> Option<Option<Constructor>> {
        self.d
            .nested_constructor(pat)
            .map_err(|err| {
                if matches!(err.cause, Cause::Arity) {
                    self.schedule.invalid = Some(self.d.locate(pat, err));
                }
            })
            .ok()
    }

    // Tree.obligations. The bound value includes this arm's default.
    // A demand for presence belongs to the original input only. A
    // default is allowed to miss and continue with another arm.
    fn part(&mut self, pat: &Node, id: Id, input: Id, frame: &mut Frame) -> Option<bool> {
        self.part_with_case_annotation(pat, id, input, frame, false)
    }

    fn part_with_case_annotation(
        &mut self,
        pat: &Node,
        id: Id,
        input: Id,
        frame: &mut Frame,
        case_annotation_allowed: bool,
    ) -> Option<bool> {
        if let Ok(group) = one(pat, K::ParenthesizedPattern)
            && !syntax::comma(&group)
            && let Ok(inner) = one(&group, K::Pattern)
        {
            // Grouping preserves the role of the whole arm, including its
            // permission to ascribe a unary nominal payload. A projection
            // or an operation packet still has its own (false) flag.
            return self.part_with_case_annotation(
                &inner,
                id,
                input,
                frame,
                case_annotation_allowed,
            );
        }
        if lists::pattern::projected_list(pat) {
            let plan = lists::pattern::Plan::read(pat)
                .map_err(|err| self.schedule.invalid = Some(self.d.locate(pat, err)))
                .ok()?;
            let item = self.g.port();
            let demand = self.g.list(item, false);
            self.g.flow(id, demand);
            return Some(
                self.list_parts(&plan, id, demand, item, frame)? && plan.width() == (0, true),
            );
        }
        if let Some(Constructor {
            tag,
            payload,
            aliases,
        }) = self.constructor_pattern(pat)?
        {
            for (name, site) in aliases {
                self.bind_payload(frame, name, id, &site)?;
            }
            if let Tag::Error(op) = tag {
                let catalog = &self.d.effects.catalog;
                let name = catalog.error_owner(op);
                let (parent, arity) = catalog.error_head(name)?;
                if arity > 1 {
                    return None;
                }
                let item = self.g.port();
                let demand = self.g.variant(
                    Head {
                        owner: Nominal::Error {
                            parent,
                            unary: arity == 1,
                        },
                        name: name.into(),
                        layout: None,
                    },
                    item,
                    false,
                );
                self.g.flow(id, demand);
                if let Some(pattern) = payload.first() {
                    let port = match catalog.error_input(op)? {
                        Payload::Parameter(0) => item,
                        input => self.payload_port(input, true)?,
                    };
                    self.part(pattern, port, port, frame)?;
                }
                return Some(false);
            }
            let Tag::Enum(key) = tag else {
                return None;
            };
            let types = self.d.types_at(pat);
            let (arity, layout) = types.layout(key.owner);
            let items = self.enum_slots(key.owner, arity);
            if self.d.lib.standard_entry && self.d.lib.exports.owner("range") == Some(key.owner) {
                self.g.require(id, Bound::RANGE);
            } else {
                let demand =
                    self.g
                        .enumeration(key.owner, types.enum_name(key.owner), &items, false);
                self.g.flow(id, demand);
            }
            if !payload.is_empty() {
                let values = if types.view_branch(key) {
                    vec![self.g.list(items[0], true); 2]
                } else if self.d.attached.parameter_fields.contains_key(&key) {
                    self.parameter_inputs(key, &items, true)?
                } else if let Some(index) = layout[key.tag] {
                    vec![items[index]]
                } else if let Some(name) = self.d.attached.variants.get(&tag) {
                    self.variant_inputs(name, true)?
                } else {
                    vec![self.fixed_payload(&types.fixed_types(key)?, true)?]
                };
                if values.len() != payload.len() {
                    return None;
                }
                let scalar_binder = case_annotation_allowed && payload.len() == 1;
                for (pattern, item) in payload.iter().zip(values) {
                    // The binder's port describes the annotated value; the
                    // payload port still describes the value being matched.
                    if scalar_binder
                        && let Some((mut binder, base, ty)) =
                            self.d.case_payload_annotation(&tag, pattern)
                    {
                        let declared = self.annotated_case_port(item, base, &ty);
                        self.bind_payload(frame, binder.binders.remove(0), declared, pattern)?;
                    } else if let Some(name) = self.d.payload_binder(pattern) {
                        self.bind_payload(frame, name, item, pattern)?;
                    } else {
                        self.part(pattern, item, item, frame)?;
                    }
                }
            }
            return Some(false);
        }
        if string_pattern(pat) {
            let names = self
                .string_bindings(frame, pat)
                .map_err(|e| {
                    if !matches!(
                        e.cause,
                        Cause::Unsupported(_) | Cause::BeforeInitialization(_)
                    ) {
                        self.schedule.invalid = Some(self.d.locate(pat, e));
                    }
                })
                .ok()?;
            self.g.require(id, Bound::scalar(Base::Str));
            for (name, value) in names {
                self.bind_payload(frame, name, value, pat)?;
            }
            return Some(false);
        }
        match single(pat).ok().map(|head| (head.kind(), head)) {
            Some((K::RecordPattern, head)) => self.record_part(&head, id, input, frame),
            // An ML-style op () has an explicit unit pattern. The
            // C-style op() has already checked the same signature.
            Some((K::ParenthesizedPattern, head)) if head.first_child().is_none() => {
                self.g.require(id, Bound::UNIT);
                Some(true)
            }
            Some((K::ParenthesizedPattern, head)) if syntax::comma(&head) => {
                self.tuple_part(&head, id, input, frame)
            }
            _ => {
                let p = Pattern::read(&self.d.lib.exports, pat).ok()?;
                let mut total = self.constrain_pattern(&p, id);
                if frame.mode == Mode::Operation && !total && !frame.packet_may_miss {
                    // An operation argument can be supplied in full.
                    // A gap in any such scalar position cannot be
                    // repaired by the default of an enclosing field.
                    total = p.covers_alternatives(pat);
                    frame.packet_may_miss = !total;
                }
                for name in p.binders {
                    self.bind_payload(frame, name, id, pat)?;
                }
                Some(total)
            }
        }
    }

    pub(super) fn tuple_case_part(
        &mut self,
        head: &Node,
        aliases: Vec<String>,
        site: &Node,
        id: Id,
        frame: &mut Frame,
    ) -> Option<bool> {
        let total = self.tuple_part(head, id, id, frame)?;
        for name in aliases {
            self.bind_payload(frame, name, id, site)?;
        }
        Some(total)
    }

    pub(super) fn record_case_part(
        &mut self,
        head: &Node,
        aliases: Vec<String>,
        site: &Node,
        id: Id,
        frame: &mut Frame,
    ) -> Option<bool> {
        frame.check_missed_record =
            self.g.closed_product(id) && !self.g.opened_products.contains_key(&id);
        let total = self.record_part(head, id, id, frame)?;
        for name in aliases {
            self.bind_payload(frame, name, id, site)?;
        }
        Some(total)
    }

    fn tuple_part(&mut self, head: &Node, id: Id, input: Id, frame: &mut Frame) -> Option<bool> {
        let mut total = true;
        let demand = self.g.port();
        let mut fields = Product::new();
        let mut supplied = Product::new();
        for (i, child) in head.children().enumerate() {
            let key = Field::Index(i);
            let item = self
                .g
                .products
                .get(&id)
                .and_then(|f| f.get(&key))
                .copied()
                .unwrap_or_else(|| self.g.port());
            let original = if input == id {
                item
            } else {
                let raw = self
                    .g
                    .products
                    .get(&input)
                    .and_then(|xs| xs.get(&key))
                    .copied()
                    .unwrap_or_else(|| self.g.port());
                supplied.insert(key.clone(), raw);
                raw
            };
            if frame.mode != Mode::Operation
                && let Some((mut pattern, base, ty)) = self
                    .d
                    .tuple_case_annotation(&child)
                    .map_err(|err| self.schedule.invalid = Some(self.d.locate(&child, err)))
                    .ok()?
            {
                let declared = self.annotated_case_port(item, base, &ty);
                self.bind_payload(frame, pattern.binders.remove(0), declared, &child)?;
            } else {
                total &= self.part(&child, item, original, frame)?;
            }
            fields.insert(key, item);
        }
        self.g.product(demand, fields, false);
        self.g.flow(id, demand);
        if input != id {
            let raw = self.g.port();
            self.g.product(raw, supplied, false);
            self.g.flow(input, raw);
        }
        Some(total)
    }

    // §9.1–3, §3b.6. A parser match may fail after any prefix.
    // Only a committed path supplies captures. The same names, including
    // aliases of the subject, must be available whichever path succeeded.
    fn string_bindings(&mut self, frame: &Frame, pat: &Node) -> Check<Vec<(String, Id)>> {
        let mut bindings: Option<Vec<(String, Id)>> = None;
        for (head, mut names) in alternatives(pat)? {
            let rule = self.d.resolve_rule(&head, &|name, site| {
                // A local parser can shadow even the built-in word.
                if frame.scope.contains_key(name) {
                    return Ok(rule::Piece::Call(name.to_owned(), site.clone(), None));
                }
                self.d.parser_reference(
                    name,
                    site,
                    self.d.global_at(frame.position, name, site)?.cloned(),
                )
            })?;
            let text = Bound::scalar(Base::Str);
            let mut fields = match rule {
                rule::Plan::Static(rule) => rule
                    .names
                    .iter()
                    .map(|k| (k.clone(), self.g.literal(text)))
                    .collect(),
                rule::Plan::Action(parts) => {
                    let catalog = &self.d.effects.catalog;
                    let (parent, _) = catalog
                        .family("std::text::parse::parse", &head)
                        .ok_or_else(|| unsupported(&head))?;
                    let row = self.g.row();
                    let fields = match self.scoped(&frame.scope).parser_fields(parts, row)? {
                        rule::Captures::Record(fields) => fields,
                        _ => Vec::new(),
                    };
                    self.g
                        .residual(row, catalog.keys(parent).collect(), frame.now);
                    fields
                }
            };
            fields.extend(names.drain(..).map(|name| (name, self.g.literal(text))));
            fields.sort_by(|a, b| a.0.cmp(&b.0));
            if let Some(pair) = fields.windows(2).find(|pair| pair[0].0 == pair[1].0) {
                return Err(error(&head, Cause::Duplicate(pair[0].0.clone())));
            }
            if let Some(first) = &mut bindings {
                if !first
                    .iter()
                    .map(|(k, _)| k)
                    .eq(fields.iter().map(|(k, _)| k))
                {
                    return Err(error(&head, Cause::AlternativeBindings));
                }
                for ((_, left), (_, right)) in first.iter_mut().zip(fields) {
                    *left = self.g.join_values(*left, right);
                }
            } else {
                bindings = Some(fields);
            }
        }
        bindings.ok_or_else(|| unsupported(pat))
    }

    // The input row is latent until the unit argument is applied.
    // Calling the rule consumes the same typed slots as a pattern, and
    // only the surrounding parse handler discharges its operations.
    pub(super) fn parser_plan(&mut self, plan: rule::Plan, site: &Node) -> Option<Id> {
        let row = self.g.row();
        let fields = match plan {
            rule::Plan::Static(p) => {
                let catalog = &self.d.effects.catalog;
                let owner = "std::text::parse::parse";
                for name in ["source", "advance", "expected"] {
                    let id = catalog.operation(owner, name, site).ok()??;
                    let (operation, _, _) = catalog.strict_operation(id, owner, site)?;
                    self.g.emit(operation, row);
                }
                self.static_fields(&p)
            }
            rule::Plan::Action(parts) => self.parser_fields(parts, row).ok()?,
        };
        let input = self.g.literal(Bound::UNIT);
        let output = self.parser_result(fields);
        Some(self.g.arrow(input, output, row))
    }

    fn static_fields(
        &mut self,
        p: &crate::recursive::branch::recognizer::Rule,
    ) -> rule::Captures<Id> {
        let values = (0..p.names.len() + p.positional)
            .map(|_| self.g.literal(Bound::scalar(Base::Str)))
            .collect();
        rule::static_result(p, values)
    }

    fn parser_result(&mut self, fields: rule::Captures<Id>) -> Id {
        let fields = match fields {
            rule::Captures::Unit => return self.g.literal(Bound::UNIT),
            rule::Captures::Single(value) => return value,
            rule::Captures::Tuple(values) => values
                .into_iter()
                .enumerate()
                .map(|(i, v)| (Field::Index(i), v))
                .collect(),
            rule::Captures::Record(values) => values
                .into_iter()
                .map(|(k, v)| (Field::Name(k), v))
                .collect(),
        };
        let result = self.g.port();
        self.g.product(result, fields, true);
        result
    }

    fn parser_fields(
        &mut self,
        parts: rule::Sequence<rule::Part>,
        row: Id,
    ) -> Check<rule::Captures<Id>> {
        let slots = parts.lower(|piece| {
            Ok(match piece {
                rule::Piece::Call(name, site, _) => {
                    let parser = self
                        .name(&name, &site, row)
                        .ok_or_else(|| unsupported(&site))?;
                    let unit = self.g.literal(Bound::UNIT);
                    self.g.call(parser, unit, None, row)
                }
                rule::Piece::Group(parts) => {
                    let fields = self.parser_fields(parts, row)?;
                    self.parser_result(fields)
                }
                rule::Piece::Primitive(crate::recursive::branch::recognizer::Atom::Rule(p)) => {
                    let fields = self.static_fields(&p);
                    self.parser_result(fields)
                }
                rule::Piece::Primitive(crate::recursive::branch::recognizer::Atom::Token(_)) => {
                    self.g.literal(Bound::UNIT)
                }
                rule::Piece::Primitive(_) => self.g.literal(Bound::scalar(Base::Str)),
            })
        })?;
        Ok(slots.captures())
    }

    fn record_part(&mut self, head: &Node, id: Id, input: Id, frame: &mut Frame) -> Option<bool> {
        let mut total = true;
        let known = self.g.products.contains_key(&id) && !self.g.spreads.contains_key(&id);
        if known && product::tuple(&self.g.products[&id]) {
            return None;
        }
        let mut fields = Product::new();
        let source = if known { id } else { self.g.port() };
        let declared = self.g.products.contains_key(&input) && !self.g.spreads.contains_key(&input);
        let mut supplied = Product::new();
        let demand = if input == id {
            source
        } else if declared {
            input
        } else {
            self.g.port()
        };
        for field in head.children() {
            if field.kind() == K::RecordPatternSpreadItem {
                let child = one(&field, K::Pattern).ok()?;
                total &= self.part(&child, id, input, frame)?;
                continue;
            }
            if field.kind() != K::RecordPatternField {
                return None;
            }
            let name = identifier(&field).ok()?;
            let key = Field::Name(name.clone());
            let mut parts = field.children().peekable();
            let nested = parts.next_if(|n| n.kind() == K::Pattern);
            let fallback = parts.next_if(|n| n.kind() == K::OperatorChain);
            if parts.next().is_some() {
                return None;
            }
            let present = self
                .g
                .products
                .get(&source)
                .and_then(|fs| fs.get(&key))
                .copied();
            // With only one unguarded value arm, no other arm
            // can account for a missing field.
            let optional = if known {
                self.g.is_optional(id, &key)
            } else {
                fallback.is_some()
                    || frame.mode != Mode::Sole
                    || (declared
                        && (self.g.is_optional(input, &key)
                            || !self.g.products[&input].contains_key(&key)))
            };
            if known && present.is_none() && fallback.is_none() {
                if !frame.check_missed_record {
                    frame.impossible = true;
                    return Some(false);
                }
                if !frame.impossible {
                    // The rest of this pattern cannot run. Keep its bindings
                    // for guard/body typing, but not its default effects.
                    frame.now = self.g.row();
                    frame.impossible = true;
                }
            }
            // No input field or runtime value is synthesized on a miss.
            // The fresh type port is constrained only by this arm's uses.
            let item = present.unwrap_or_else(|| self.g.port());
            if !known {
                if fields.insert(key.clone(), item).is_some() {
                    return None;
                }
                if optional {
                    self.g
                        .optional
                        .entry(source)
                        .or_default()
                        .insert(key.clone());
                }
            }
            let site = field.text_range().start().into();
            let original = if input == id {
                item
            } else if declared {
                self.g.products[&input].get(&key).copied().unwrap_or(item)
            } else {
                let raw = self.g.port();
                supplied.insert(key.clone(), raw);
                self.g
                    .optional
                    .entry(demand)
                    .or_default()
                    .insert(key.clone());
                raw
            };
            let value = if let Some(body) = fallback {
                if known && present.is_some() && !optional {
                    self.schedule.invalid = Some(self.d.locate(&field, mismatch(&field)));
                    return None;
                }
                let effects = self.g.row();
                let mut nested = Source {
                    marker: None,
                    params: &frame.scope,
                    position: frame.position,
                    d: self.d,
                    locals: self.locals,
                    g: self.g,
                    dots: self.dots,
                    owner: self.owner,
                    in_arm: true,
                    schedule: self.schedule,
                };
                let default = nested.expr(&body, effects)?;
                if known && present.is_none() {
                    frame.optional.push((site, Missing::Certain));
                    self.g.include(effects, frame.now);
                    default
                } else if optional {
                    frame.optional.push((site, Missing::Possible));
                    let bound =
                        self.g
                            .or_else(source, key, item, default, Some((effects, frame.now)));
                    self.g.representation_site(bound, &field);
                    bound
                } else {
                    item
                }
            } else {
                total &= !optional;
                if optional {
                    if declared {
                        if !self.g.products[&input].contains_key(&key) {
                            frame.optional.push((site, Missing::Certain));
                        } else if self.g.is_optional(input, &key) {
                            frame.optional.push((site, Missing::Possible));
                        }
                    } else {
                        if frame.mode == Mode::Collective {
                            frame.optional.push((site, Missing::Inferred));
                        }
                        frame.open.push((demand, key, site));
                    }
                }
                item
            };
            if let Some(child) = nested {
                // A sole unguarded arm may demand a field from both
                // producers together. Still respect declared optionality.
                let raw = if (known && present.is_none())
                    || (frame.mode == Mode::Sole && !self.g.products.contains_key(&original))
                {
                    value
                } else {
                    original
                };
                if frame.mode != Mode::Operation
                    && let Some((mut pattern, base, ty)) = self
                        .d
                        .record_case_annotation(&child)
                        .map_err(|err| self.schedule.invalid = Some(self.d.locate(&child, err)))
                        .ok()?
                {
                    // Preserve the original field and presence demand.
                    // Only the binder receives the annotated scalar view.
                    let declared = self.annotated_case_port(value, base, &ty);
                    self.bind_payload(frame, pattern.binders.remove(0), declared, &child)?;
                } else {
                    total &= self.part(&child, value, raw, frame)?;
                }
            } else {
                self.bind_payload(frame, name, value, &field)?;
            }
            if frame.impossible && !frame.check_missed_record {
                return Some(false);
            }
        }
        if !known {
            self.g.product(source, fields, false);
            self.g.flow(id, source);
        }
        if input != id && !declared {
            self.g.product(demand, supplied, false);
            self.g.flow(input, demand);
        }
        Some(total)
    }

    // Join only the bindings introduced by these choices. An outer
    // local with a matching spelling cannot repair a missing binder.
    pub(super) fn join_case_choices(
        &mut self,
        into: &mut Frame,
        from: Frame,
        site: &Node,
    ) -> Option<()> {
        if into.bound != from.bound {
            self.schedule.invalid =
                Some(self.d.locate(site, error(site, Cause::AlternativeBindings)));
            return None;
        }
        // Use the deterministic spelling order across independently
        // allocated frames so schemes do not depend on hash iteration.
        let mut names = into.bound.iter().collect::<Vec<_>>();
        names.sort_unstable();
        for name in names {
            let port = into.scope.get_mut(name)?;
            let other = from.scope.get(name).copied()?;
            if *port != other {
                *port = self.g.join_values(*port, other);
            }
        }
        Some(())
    }

    pub(super) fn bind_payload(
        &mut self,
        frame: &mut Frame,
        name: String,
        id: Id,
        site: &Node,
    ) -> Option<()> {
        if name != "_" {
            if !frame.bound.insert(name.clone()) {
                self.schedule.invalid =
                    Some(self.d.locate(site, error(site, Cause::Duplicate(name))));
                return None;
            }
            frame.scope.insert(name, id);
        }
        Some(())
    }
}
