//! One element center per list register, independent of runtime length.
//! Only transfer instructions read/write the list value. The scalar
//! solver sees the flow of element types through that same register.
use super::*;
use crate::recursive::branch::{
    ListSpan,
    lists::{Instruction, Op as ListOp},
};

pub(super) use crate::recursive::branch::lists::RowShape;
// An owned exit may save the existing list in the return slot.
// This form preserves its representation and has one continuing successor.
pub(super) fn plain_alias(step: &Step) -> Option<(usize, usize)> {
    let Step::List(inst) = step else { return None };
    let ListOp::Alias(from) = inst.op else {
        return None;
    };
    inst.cast.is_none().then_some((inst.to, from))
}

// A flat pack only writes the constructed scalar list; unlike indexed
// reads and selection batches, it has one continuing successor.
pub(super) fn is_plain_pack(step: &Step) -> bool {
    matches!(step, Step::List(inst) if inst.cast.is_none() && matches!(inst.op, ListOp::Pack(_)))
}

#[cfg(test)]
pub(super) fn pack_replay(step: &Step) -> Option<(usize, Vec<usize>, &'static str)> {
    let Step::List(inst) = step else { return None };
    if inst.cast.is_some() {
        return None;
    }
    let (inputs, kind) = match &inst.op {
        ListOp::Pack(inputs) => (inputs, "generic"),
        ListOp::PackInts(inputs) => (inputs, "ints"),
        ListOp::PackFloats(inputs) => (inputs, "floats"),
        _ => return None,
    };
    Some((inst.to, inputs.clone(), kind))
}

// Flattening scalar rows stores their sizes first and reuses the only payload
// or joins those same row registers. An unrelated (possibly layout-dependent)
// append is not a certificate for this representation.
pub(super) enum RowColumn<'a> {
    Lengths(&'a [usize]),
    Append([usize; 2]),
    Concat(&'a [usize]),
}

impl RowColumn<'_> {
    pub(super) fn sources(&self) -> &[usize] {
        match self {
            Self::Lengths(xs) | Self::Concat(xs) => xs,
            Self::Append(xs) => xs,
        }
    }
}

pub(super) fn row_column(step: &Step) -> Option<(usize, RowColumn<'_>)> {
    let Step::List(inst) = step else { return None };
    if inst.cast.is_some() {
        return None;
    }
    let op = match &inst.op {
        ListOp::Lengths(xs) => RowColumn::Lengths(xs),
        ListOp::Append(a, b) => RowColumn::Append([*a, *b]),
        ListOp::Concat(xs) => RowColumn::Concat(xs),
        _ => return None,
    };
    Some((inst.to, op))
}

pub(super) fn is_row_column(steps: &[Step], pc: usize) -> bool {
    let Some((to, op)) = row_column(&steps[pc]) else {
        return false;
    };
    let inputs = op.sources();
    match &op {
        RowColumn::Lengths(_) => !inputs.is_empty() && inputs.iter().all(|&src| src < to),
        RowColumn::Concat(_) if inputs.len() < 3 => false,
        RowColumn::Append(_) | RowColumn::Concat(_) => {
            matches!(pc.checked_sub(1).and_then(|prev| row_column(&steps[prev])),
                Some((lengths, RowColumn::Lengths(rows))) if lengths < to
                    && rows == inputs && rows.iter().all(|&src| src < lengths))
        }
    }
}

/// A resolved list join selects one evaluated arm. A pending-layout writer
/// can become a scalar evaluation during preparation and is not admitted here.
pub(super) fn plain_selection(
    step: &Step,
    publish: &[Event],
) -> Option<(usize, usize, usize, usize)> {
    let Step::List(inst) = step else { return None };
    let ListOp::Select { test, yes, no } = inst.op else {
        return None;
    };
    let concrete = |i| matches!(publish.get(i), Some(Event::List { .. }));
    (inst.cast.is_none()
        && concrete(inst.to)
        && concrete(yes)
        && concrete(no)
        && test < inst.to
        && yes < inst.to
        && no < inst.to)
        .then_some((test, inst.to, yes, no))
}

// This scalar length read has no alternate continuing outer successor
// and cannot be batched as a list selection.
pub(super) fn is_length_read(step: &Step) -> bool {
    matches!(step, Step::List(inst) if inst.cast.is_none() && matches!(inst.op, ListOp::Length(_)))
}

pub(super) const VIEW: &str = super::super::declarations::Scope::VIEW;
mod columns;
mod equality;
mod items;
mod packed;
mod segments;
mod slice;
mod stored;
#[cfg(test)]
mod vacant;
pub(super) use items::{Entry, Items};
pub(super) use packed::Packed;
pub(super) use segments::{Run, Segment, length as segments_length};
pub(super) mod pattern;
pub(super) use columns::{
    ColumnView, Columns, Completion, RecordLayout, argument_shape, has_optional_field,
    has_record_view, opaque_shape, packet_shape, shape as row_shape,
};

// A monomorphic operation has already fixed the element representation.
// A builder can instead select it once, before its first use (§6.5).
#[derive(Clone, Copy)]
pub(super) enum Writer {
    Fixed(Base),
    Build(usize),
    // The widening copy at an immutable list binding preserves length.
    // Other aliases include update slots, such as a fold accumulator.
    View(usize),
    // An immutable result known to have length zero. It still owns
    // its builder and retains a single element center.
    EmptyBuild(usize),
    // A unique frozen packet can retain zero length without lending
    // its producer's builder to the newly opened slot.
    EmptyCapture(Option<Base>),
    // A bare [] is never pinned in place. Each constraint first
    // creates its own alias, so the original stays polymorphic.
    Empty,
}

impl Writer {
    pub(super) fn builder(self) -> Option<usize> {
        match self {
            Self::Build(pc) | Self::View(pc) | Self::EmptyBuild(pc) => Some(pc),
            Self::Empty | Self::EmptyCapture(_) | Self::Fixed(_) => None,
        }
    }
}

pub(super) fn ungroup_element(item: Node) -> Check<Node> {
    let mut arg = item;
    while let Ok(group) = one(&arg, K::ParenthesizedTypeGroup) {
        if group.first_child().is_none() || product::comma(&group) {
            break;
        }
        arg = one(&group, K::TypeExpression)?;
    }
    Ok(arg)
}

pub(super) fn element_type(
    types: &super::super::declarations::Scope,
    ty: &Node,
    apply: &Node,
) -> Check<Base> {
    if !has_tokens(ty, [K::Identifier]) || identifier(ty)? != "list" {
        return Err(mismatch(ty));
    }
    let item = ungroup_element(one(apply, K::TypeExpression)?)?;
    scalar_element(types, &item)
}

pub(super) fn scalar_element(types: &super::super::declarations::Scope, arg: &Node) -> Check<Base> {
    if !super::super::aliases::atomic(arg) || !has_tokens(arg, [K::Identifier]) {
        return Err(unsupported(arg));
    }
    types
        .aliases
        .primitive_at(arg, &identifier(arg)?)
        .ok_or_else(|| unsupported(arg))
}

// Resolve only the installed declaration. A lexical std takes precedence,
// including while lowering the checked source to CPS.
pub(super) fn list_head(
    lib: &Prelude,
    link: Option<&super::super::modules::Link>,
    ty: &Node,
    numeric: bool,
) -> bool {
    let green = ty.green();
    let Some(name) = identifier_token(&green, ty.kind()) else {
        return false;
    };
    if name == "list"
        || lib.standard_entry && (name == "array" || numeric && matches!(name, "vec" | "mat"))
    {
        return has_tokens(ty, [K::Identifier]) && !super::super::aliases::has_path(ty);
    }
    name == "std" && linked::standard_type_path(lib, link, ty, ["data", "list", "list"], true)
}

pub(super) fn list_argument(
    lib: &Prelude,
    link: Option<&super::super::modules::Link>,
    ty: &Node,
    numeric: bool,
) -> Option<Node> {
    if !list_head(lib, link, ty, numeric) {
        return None;
    }
    let mut parts = ty.children().peekable();
    parts.next_if(|p| p.kind() == K::BracketRow);
    while parts.next_if(|p| p.kind() == K::TypePathTail).is_some() {}
    match (parts.next(), parts.next()) {
        (Some(arg), None) if arg.kind() == K::TypeApplyArgument => Some(arg),
        _ => None,
    }
}

// A written name is not necessarily the installed sequence declaration.
// Share this lexical decision with CPS rather than rebuilding it from a
// spelling or from the runtime namespace.
pub(super) struct SequenceScope<'a> {
    pub(super) lib: &'a Prelude,
    pub(super) link: Option<&'a super::super::modules::Link>,
    pub(super) bundled: &'a text::Modules,
    pub(super) types: &'a super::super::declarations::Scope,
    pub(super) shapes: &'a Shapes,
}

impl SequenceScope<'_> {
    fn shadowed(&self, ty: &Node) -> bool {
        identifier_text(ty).is_ok_and(|name| {
            let name = name.as_ref();
            if !matches!(name, "list" | "array" | "vec" | "mat") {
                return false;
            }
            let scope = self.bundled.types_at(ty, self.types, &self.lib.exports);
            scope.declared_type(name)
                || scope.aliases.contains_at(ty, name)
                || self.bundled.annotation(name, ty) != name
                || self.link.is_some_and(|link| {
                    link.applied_structure_annotation(ty).is_some()
                        || link.endpoint_structure(ty).is_some()
                        || link.flat
                            && self.shapes.contains_key(name)
                            && matches!(link.source_of(ty), Some(None))
                })
                || self.link.is_none() && self.shapes.contains_key(name)
        })
    }

    pub(super) fn argument(&self, ty: &Node, numeric: bool) -> Option<Node> {
        list_argument(self.lib, self.link, ty, numeric).filter(|_| !self.shadowed(ty))
    }
}

impl Driver<'_> {
    pub(super) fn sequence_scope(&self) -> SequenceScope<'_> {
        SequenceScope {
            lib: self.lib,
            link: self.link,
            bundled: &self.bundled,
            types: &self.types,
            shapes: &self.shapes,
        }
    }

    fn sequence_head_shadowed(&self, ty: &Node) -> bool {
        self.sequence_scope().shadowed(ty)
    }

    pub(super) fn is_list_annotation(&self, ty: &Node) -> bool {
        list_head(self.lib, self.link, ty, false) && !self.sequence_head_shadowed(ty)
    }

    pub(super) fn annotation_list_argument(&self, ty: &Node) -> Check<Node> {
        self.sequence_scope()
            .argument(ty, true)
            .ok_or_else(|| unsupported(ty))
    }

    // Resolve a parameterless list, array or option alias in the
    // declaration's scope before reading the item or the payload.
    pub(super) fn declared_column(&self, ty: &Node) -> Option<Node> {
        if !super::super::aliases::atomic(ty) {
            return None;
        }
        let declared = self.types_at(ty).aliases.declared_at(ty)?;
        if list_argument(self.lib, self.link, &declared, false).is_none()
            || self.sequence_head_shadowed(&declared)
        {
            self.option_column_argument(&declared)?;
        }
        Some(declared)
    }

    pub(super) fn top_list_annotation(&self, ty: &Node) -> bool {
        self.is_list_annotation(ty)
            && self
                .annotation_list_argument(ty)
                .and_then(|arg| one(&arg, K::TypeExpression))
                .and_then(ungroup_element)
                .is_ok_and(|item| self.denotes_top(&item))
    }

    pub(super) fn structural_list_annotation(&self, ty: &Node) -> bool {
        let Some(arg) = self.sequence_scope().argument(ty, false) else {
            return false;
        };
        let Ok(item) = one(&arg, K::TypeExpression).and_then(ungroup_element) else {
            return false;
        };
        let aliases = &self.types_at(&item).aliases;
        self.denotes_top(&item)
            || aliases.unit(&item)
            // A nested list has a full element annotation, not a scalar tag.
            || self.is_list_annotation(&item)
            || self.stored_item_depth(&item).is_some()
            || self.declared_column(&item).is_some()
            || self.closed_record_owner(&item).is_some()
            || self.option_column_argument(&item).is_some()
            || aliases.record(&item, false).is_some()
            || aliases
                .plain_at(&item)
                .as_ref()
                .unwrap_or(&item)
                .children()
                .any(|n| matches!(n.kind(), K::NamedRecordType | K::ParenthesizedTypeGroup))
    }

    pub(super) fn annotation_scalar_element(&self, ty: &Node) -> Check<Base> {
        let arg = self.annotation_list_argument(ty)?;
        let item = ungroup_element(one(&arg, K::TypeExpression)?)?;
        if !item
            .first_child()
            .is_some_and(|node| node.kind() == K::BracketRow)
            && self.standard_str_annotation(&item)
        {
            return Ok(Base::Str);
        }
        scalar_element(&self.types, &item)
    }

    pub(super) fn view_input(&mut self, xs: Data, site: &Node) -> Check<Data> {
        match self.list_input(xs) {
            value if value.is_sequence() => Ok(value),
            _ => Err(mismatch(site)),
        }
    }

    pub(super) fn list_slot(&mut self, ty: Expr) -> usize {
        let id = self.transfer_cell(ty);
        self.publish[id] = Event::List {
            writer: None,
            tag: None,
        };
        id
    }

    pub(super) fn fixed_list_slot(&mut self, ty: Expr, base: Base) -> usize {
        let id = self.transfer_cell(ty);
        self.publish[id] = Event::List {
            writer: Some(Writer::Fixed(base)),
            tag: None,
        };
        self.list_roots.push((id, base));
        id
    }

    pub(super) fn list_tag(&self, id: usize) -> Option<Base> {
        match self.publish.get(id)? {
            Event::List { tag, .. } => *tag,
            _ => None,
        }
    }

    pub(super) fn text_input(&mut self, texts: Rc<[Arc<str>]>) -> usize {
        self.emit_list(ListOp::Texts(texts), product::text(""))
    }

    pub(super) fn emit_list(&mut self, op: ListOp, ty: Expr) -> usize {
        let to = self.transfer_cell(ty);
        let tag = if self.attached.list_keys || self.lib.standard_entry {
            let tag = |id| self.fixed_list(id).or_else(|| self.list_tag(id));
            let merge = |x, y| match (x, y) {
                (Some(a), Some(b)) if a != b => None,
                (a, b) => a.or(b),
            };
            match &op {
                ListOp::Alias(i)
                | ListOp::Half { source: i, .. }
                | ListOp::Segment {
                    values: i,
                    window: crate::recursive::branch::lists::RowWindow::Slice(..),
                    ..
                }
                | ListOp::Trim { source: i, .. }
                | ListOp::Replace { source: i, .. } => tag(*i),
                ListOp::Append(a, b) | ListOp::Select { yes: a, no: b, .. } => {
                    merge(tag(*a), tag(*b))
                }
                ListOp::Concat(ids) => ids.iter().copied().map(tag).fold(None, merge),
                ListOp::Lengths(_) | ListOp::FieldPresence { .. } => Some(Base::Int),
                _ => None,
            }
        } else {
            None
        };
        let writer = if matches!(&op, ListOp::Pack(v) if v.is_empty()) {
            Writer::Empty
        } else if self.empty_result(&op, None) {
            Writer::EmptyBuild(self.steps.len())
        } else {
            Writer::Build(self.steps.len())
        };
        self.publish[to] = Event::List {
            writer: Some(writer),
            tag,
        };
        self.steps
            .push(Step::List(Box::new(Instruction { to, op, cast: None })));
        to
    }

    pub(super) fn element(&mut self, op: ListOp, ty: Expr) -> Expr {
        let to = self.transfer_cell(ty);
        self.steps
            .push(Step::List(Box::new(Instruction { to, op, cast: None })));
        Expr::Read(to + 1)
    }

    pub(super) fn list_literal(&mut self, env: &mut Env, site: &Node) -> Check<Data> {
        let mut pending = Vec::new();
        let mut result = None;
        for item in site.children() {
            if item.kind() != K::ListExpressionSpreadItem {
                pending.push(self.expr(env, &item)?);
                continue;
            }
            if !pending.is_empty() {
                let part = self.literal_part(std::mem::take(&mut pending), site)?;
                result = Some(self.extend_literal(result, part, site)?);
            }
            let spread = self.expr(env, &one(&item, K::OperatorChain)?)?;
            let part = match self.list_input(spread) {
                seq @ (Data::Sequence(_) | Data::Columns(_) | Data::Segments(_)) => seq,
                Data::List(items) => Data::List(items),
                Data::Range(range) => {
                    let flow::Range {
                        start,
                        end: Some(end),
                        bounded: None,
                        ..
                    } = Rc::unwrap_or_clone(range)
                    else {
                        return Err(unsupported(&item));
                    };
                    let a = self.slot(start);
                    let b = self.slot(end);
                    Data::Sequence(self.emit_list(ListOp::Range(a, b), Expr::Read(a + 1)))
                }
                Data::Never(_) => return Ok(Data::Never(None)),
                _ => return Err(unsupported(&item)),
            };
            result = Some(self.extend_literal(result, part, site)?);
        }
        let Some(mut result) = result else {
            return self.literal_part(pending, site);
        };
        if !pending.is_empty() {
            let part = self.literal_part(pending, site)?;
            result = self.extend_literal(Some(result), part, site)?;
        }
        // Spread materializes a fresh outer array. An inner list still
        // has the same invariant element type as in the input.
        let mut flatten = |i| self.emit_list(ListOp::Flatten(i), Expr::Read(i + 1));
        match result {
            Data::List(items) => Ok(Data::List(items.rebuild(items.to_vec()))),
            Data::Segments(mut parts) => {
                // A spread constructs a fresh outer array even with
                // just one boxed source. Start its length provenance
                // here, as Flatten does for scalar and product columns.
                if let Some(last) = Rc::make_mut(&mut parts).last_mut() {
                    let end = self.push(Expr::Read(last.end + 1), Event::Private);
                    last.end = self.slot(end);
                }
                Ok(Data::Segments(parts))
            }
            Data::Sequence(i) => Ok(Data::Sequence(flatten(i))),
            Data::Columns(cols) => {
                // ArrayVariance.append_bounds_iff. Each column is a
                // fresh builder. The source supplies lower bounds only.
                let slots: Rc<[usize]> = cols.iter().copied().map(flatten).collect();
                Ok(Data::Columns(Columns {
                    shape: cols.shape,
                    slots,
                }))
            }
            _ => Err(mismatch(site)),
        }
    }

    pub(super) fn literal_part(&mut self, mut pending: Vec<Data>, site: &Node) -> Check<Data> {
        if let Some(cols) = self.pack_columns(&mut pending, site)? {
            return Ok(Data::Columns(cols));
        }
        if pending.iter().any(|v| {
            !matches!(
                v,
                Data::Scalar(..) | Data::Inferred(..) | Data::Pending(_) | Data::Never(_)
            )
        }) {
            return Ok(Data::List(Items::literal(
                pending,
                self.decisions.top_lists.get(site).cloned(),
            )));
        }
        self.pack(pending, site).map(Data::Sequence)
    }

    fn extend_literal(&mut self, left: Option<Data>, mut right: Data, site: &Node) -> Check<Data> {
        let Some(mut left) = left else {
            return Ok(right);
        };
        self.align_columns(&mut left, &mut right);
        // §6.5. Both scalar and product spreads construct a fresh
        // literal. Only the public + links its operands to the result.
        let mut append = |a, b| self.emit_list(ListOp::Append(a, b), center(&[a, b]));
        match (left, right) {
            (Data::Sequence(a), Data::Sequence(b)) => Ok(Data::Sequence(append(a, b))),
            (Data::Columns(a), Data::Columns(b)) if a.shape == b.shape => {
                let slots = a
                    .iter()
                    .zip(b.iter())
                    .map(|(&x, &y)| append(x, y))
                    .collect();
                Ok(Data::Columns(Columns {
                    shape: a.shape,
                    slots,
                }))
            }
            (a, b) => self.combine_items(&a, &b, site),
        }
    }

    pub(super) fn pack(&mut self, items: Vec<Data>, site: &Node) -> Check<usize> {
        // Retain the representation of a homogeneous literal for the
        // same dictionary dispatch as a list with a pinned center.
        let tag = items
            .first()
            .and_then(Data::upper_tag)
            .filter(|t| items.iter().all(|x| x.upper_tag() == Some(*t)));
        let ids = items
            .into_iter()
            .map(|v| match v {
                // No execution reaches this pack. The list shape still
                // seeds a recursively reinstalled arm when all paths reject.
                Data::Never(_) => Ok(self.transfer_cell(center(&[]))),
                _ => {
                    let e = self.scalar_input(v, site).scalar(site)?.1;
                    Ok(self.slot(e))
                }
            })
            .collect::<Check<Vec<_>>>()?;
        let ty = center(&ids);
        let id = self.emit_list(ListOp::Pack(ids), ty);
        if let Event::List { tag: saved, .. } = &mut self.publish[id] {
            *saved = tag;
        }
        Ok(id)
    }

    // A nonempty column of nil or [] has initialized lengths,
    // but no payload to fix the representation of its child.
    pub(super) fn has_empty_column(&self, value: &Data) -> bool {
        match value {
            Data::Sequence(i) => self.general_empty(*i),
            Data::Columns(xs) => xs.iter().any(|&i| self.general_empty(i)),
            _ => false,
        }
    }

    // Compute a length fact once per writer. An Alias may also
    // initialize an update slot (e.g. a fold seed), which can change
    // on a later iteration. Such a slot cannot inherit this fact.
    fn empty_result(&self, op: &ListOp, assuming: Option<usize>) -> bool {
        let empty = |i| Some(i) == assuming || self.known_empty(i);
        match op {
            // A spread copies its input and preserves zero length.
            ListOp::Flatten(i)
            | ListOp::FieldPresence { source: i, .. }
            | ListOp::Half { source: i, .. }
            | ListOp::Trim { source: i, .. } => empty(*i),
            ListOp::Append(a, b) | ListOp::Select { yes: a, no: b, .. } => empty(*a) && empty(*b),
            ListOp::Concat(ids) => ids.iter().all(|i| empty(*i)),
            ListOp::Segment { values, window, .. }
                if !matches!(
                    window,
                    crate::recursive::branch::lists::RowWindow::Replace { .. }
                ) =>
            {
                empty(*values)
            }
            _ => false,
        }
    }

    pub(super) fn known_empty(&self, i: usize) -> bool {
        matches!(
            self.list_writer(i),
            Some(Writer::Empty | Writer::EmptyBuild(_) | Writer::EmptyCapture(_))
        )
    }

    // §4.7. The graph shares a computed result's element center.
    // It can have a zero-length structural view at a solved use even
    // though the result itself cannot be generalized like a bare [].
    pub(super) fn unpinned_empty(&self, i: usize) -> bool {
        self.known_empty(i) && self.fixed_list(i).is_none()
    }

    pub(super) fn general_empty(&self, i: usize) -> bool {
        matches!(self.list_writer(i), Some(Writer::Empty))
    }

    // Only a fresh alias can inherit the source length. An accumulator
    // also needs a proof that every update preserves zero length.
    fn empty_alias(&self, slot: usize) -> Option<usize> {
        let Writer::Build(pc) = self.list_writer(slot)? else {
            return None;
        };
        let Step::List(inst) = &self.steps[pc] else {
            return None;
        };
        let ListOp::Alias(from) = inst.op else {
            return None;
        };
        self.known_empty(from).then_some(pc)
    }

    pub(super) fn mark_list_view(&mut self, value: &Data) {
        let mut mark = |i: usize| {
            let clear = self.empty_alias(i);
            if let Event::List {
                writer: Some(w), ..
            } = &mut self.publish[i]
                && let Writer::Build(pc) = *w
            {
                *w = if clear.is_some() {
                    Writer::EmptyBuild(pc)
                } else {
                    Writer::View(pc)
                };
            }
        };
        if let Data::Columns(cols) = value {
            for &i in cols.iter() {
                mark(i);
            }
        } else if let Some(first) = arrays::Uses::sequence_register(value) {
            mark(first);
        }
    }

    fn preserves_empty(&self, to: usize, from: usize) -> bool {
        if from == to || self.known_empty(from) {
            return true;
        }
        let Some(Writer::Build(pc)) = self.list_writer(from) else {
            return false;
        };
        matches!(&self.steps[pc], Step::List(inst) if self.empty_result(&inst.op, Some(to)))
    }

    // VacantColumns.exact. The private columns of a fold receive
    // writes through Step::Set in write_joined. Check the actual
    // sources after column completion. Each candidate assumes only
    // its own emptiness, never that of another mutable lane.
    pub(super) fn finish_column_fold(&mut self, state: &Data, start: usize) {
        let Data::Columns(cols) = state else {
            return;
        };
        let mut kept: HashMap<_, _> = cols
            .iter()
            .filter_map(|&i| self.empty_alias(i).map(|pc| (i, pc)))
            .collect();
        if kept.is_empty() {
            return;
        }
        for step in &self.steps[start..] {
            if let Step::Set { to, from } = *step
                && kept.contains_key(&to)
                && !self.preserves_empty(to, from)
            {
                kept.remove(&to);
            }
        }
        #[cfg(test)]
        vacant::record(self, cols, start, &kept);
        for (i, pc) in kept {
            if let Event::List { writer, .. } = &mut self.publish[i] {
                *writer = Some(Writer::EmptyBuild(pc));
            }
        }
    }

    pub(super) fn bind_list(&mut self, i: usize, body: &Node) -> Data {
        let literal = super::super::expressions::strip(body)
            .and_then(|chain| single(&chain))
            .is_ok_and(|n| matches!(n.kind(), K::ListExpression | K::IdentifierExpression));
        // Bare [] and its aliases remain schemes. An application returning
        // an empty list has its own single weak center (§4.7).
        if !literal && self.general_empty(i) {
            // The new binding is monomorphic, but it still has length
            // zero. Set the fact here, before any subsequent allocation
            // of mutable slots by copy_list.
            let pc = self.steps.len();
            let to = self.copy_list(i);
            if let Event::List { writer, .. } = &mut self.publish[to] {
                *writer = Some(Writer::EmptyBuild(pc));
            }
            Data::Sequence(to)
        } else if self.list_writer(i).is_none() {
            Data::Sequence(self.copy_list(i))
        } else {
            Data::Sequence(i)
        }
    }

    pub(super) fn demand_list(&mut self, i: usize, ty: &Node, site: &Node) -> Check<Data> {
        if !self.is_list_annotation(ty) {
            return Err(mismatch(site));
        }
        let target = self.annotation_scalar_element(ty)?;
        self.pin_list(i, target, site).map(Data::Sequence)
    }

    pub(super) fn fixed_list(&self, i: usize) -> Option<Base> {
        match self.list_writer(i)? {
            Writer::Empty => None,
            Writer::EmptyCapture(b) => b,
            Writer::Fixed(base) => Some(base),
            Writer::View(pc) | Writer::Build(pc) | Writer::EmptyBuild(pc) => {
                let Step::List(writer) = &self.steps[pc] else {
                    unreachable!("list writer")
                };
                writer.cast
            }
        }
    }

    pub(super) fn pin_list(&mut self, mut i: usize, target: Base, site: &Node) -> Check<usize> {
        if let Some(old) = self.fixed_list(i) {
            return if old == target {
                Ok(i)
            } else {
                Err(mismatch(site))
            };
        }
        if matches!(
            self.list_writer(i),
            None | Some(Writer::Empty | Writer::EmptyCapture(_))
        ) {
            let from = i;
            i = self.emit_list(ListOp::Alias(i), Expr::Read(i + 1));
            self.list_links.push((from, i));
        }
        let Some(pc) = self.list_writer(i).and_then(Writer::builder) else {
            unreachable!("unconstrained list builder")
        };
        self.list_roots.push((i, target));
        self.cast_list(i, pc, target);
        Ok(i)
    }

    pub(super) fn cast_list(&mut self, i: usize, pc: usize, target: Base) {
        let Step::List(writer) = &mut self.steps[pc] else {
            unreachable!("list writer")
        };
        if let Some(capture) = &mut self.cps {
            capture.pins.insert(i, target);
        }
        writer.cast = Some(target);
        let init = std::mem::replace(&mut self.cells[i], Expr::Read(0));
        self.cells[i] = ascribe(init, writer.cast);
    }

    pub(super) fn append_list(&mut self, a: usize, b: usize) -> usize {
        // §6.5. The public + shares one parameter with both operands.
        let to = self.emit_list(ListOp::Append(a, b), center(&[a, b]));
        self.list_links.extend([(to, a), (to, b)]);
        to
    }

    pub(super) fn select_list(&mut self, test: usize, yes: usize, no: usize) -> usize {
        // Both branches still execute under their original guards.
        // Preserve a polymorphic empty result across the return boundary.
        // A computed binding will restrict its own copy in bind_list.
        if self.general_empty(yes) && self.general_empty(no) {
            return self.emit_list(ListOp::Pack(Vec::new()), center(&[]));
        }
        let to = self.emit_list(ListOp::Select { test, yes, no }, center(&[yes, no]));
        self.list_links.extend([(to, yes), (to, no)]);
        to
    }

    pub(super) fn copy_list(&mut self, src: usize) -> usize {
        let to = self.emit_list(ListOp::Alias(src), Expr::Read(src + 1));
        self.list_links.push((src, to));
        to
    }

    pub(super) fn index_value(
        &mut self,
        env: &Env,
        value: Data,
        key: Data,
        site: &Node,
        arg: &Node,
    ) -> Check<Data> {
        // An untagged scalar needs the graph's choice of built-in text
        // indexing. A range alone is also a valid key for a list.
        let selected = || {
            env.representations
                .as_ref()
                .and_then(|p| p.index_key(site))
                .or_else(|| self.decisions.representations.get(site).copied())
        };
        let text = value.upper_tag() == Some(Base::Str)
            || (matches!(value, Data::Inferred(_, None))
                && site.kind() == K::IndexTail
                && selected() == Some(Base::Str));
        if text && self.attached.explicit_index(site).is_none() {
            if let Data::Range(span) = &key {
                return self.read_string_slice(value, span, site);
            }
            if key.upper_tag() == Some(Base::Int) {
                return self.call_index_helper(
                    env,
                    value,
                    key,
                    site,
                    text::STRINGS,
                    "std::text::str::index_raw",
                );
            }
        }
        if self.attached.keyed_receiver(&value)
            && (self.attached.index_method("index", site)
                || self.attached.explicit_index(site).is_some())
        {
            return self.call_dictionary(env, value, "index", key, site, site);
        }
        if key.is_sequence() && value.is_sequence() && self.attached.explicit_index(site).is_none()
        {
            let base = selected().or_else(|| match &key {
                Data::Sequence(i) => self.fixed_list(*i).or_else(|| self.list_tag(*i)),
                Data::List(xs) => xs.first().and_then(Data::upper_tag),
                _ => None,
            });
            let path = match base {
                Some(Base::Bool) => "std::data::list::select_mask",
                Some(Base::Int) | None => "std::data::list::gather_positions",
                _ => return Err(mismatch(arg)),
            };
            return self.call_index_helper(env, value, key, site, text::LIST, path);
        }
        if site.kind() == K::IndexTail
            && let Some(facts) = &mut self.cps
        {
            facts.select(site, cps::Selection::Other);
        }
        if let Data::Range(span) = key {
            let xs = self.list_input(value);
            return self.slice_list(xs, &span, site);
        }
        let index = self.scalar_input(key, arg).int(arg)?;
        self.read_item(value, index, site)
    }

    fn call_index_helper(
        &mut self,
        env: &Env,
        value: Data,
        key: Data,
        site: &Node,
        module: &str,
        path: &str,
    ) -> Check<Data> {
        self.load_library(module)?;
        let fun = self
            .bundled
            .imported(path)
            .ok_or_else(|| unsupported(site))?
            .clone();
        if let Some(facts) = &mut self.cps {
            facts.select(site, cps::Selection::Default(path.to_owned()));
        }
        let partial = self.supply(env, fun, value, site)?;
        self.supply(env, partial, key, site)
    }

    // A nonterminal writable index uses the same physical list
    // representation and checked offsets as an ordinary subscript.
    pub(super) fn read_item(&mut self, value: Data, index: Expr, site: &Node) -> Check<Data> {
        match self.list_input(value) {
            Data::Choice(slot)
                if self.effects.closure_bodies(slot).is_some_and(|mut arms| {
                    arms.next().is_some_and(Data::is_sequence) && arms.all(Data::is_sequence)
                }) =>
            {
                self.dispatch(slot, site, |d, item| d.read_item(item, index.clone(), site))
            }
            Data::Sequence(xs) => Ok(self.list_index(xs, index)),
            Data::List(items) => self.index_items(&items, index, site),
            Data::Segments(parts) => self.segment_item(&parts, index, false, site),
            Data::Packed(xs) => {
                let key = self.slot(index);
                let op = ListOp::CheckedOffset {
                    lo: xs.lo,
                    hi: xs.hi,
                    key,
                };
                let offset = self.element(op, Expr::Literal(Value::Num(0.into())));
                self.packed_item(&xs, offset, site)
            }
            Data::Columns(cols) => {
                let key = self.slot(index);
                cols.read(self, key, false, site)
            }
            _ => Err(mismatch(site)),
        }
    }

    // DispatchRegisters.Tag.read_pack. Every element of a homogeneous
    // literal supplied the same key. A candidate used to pin an entire
    // list (notably after Replace or Concat) is not evidence for a read.
    fn element_key(&self, mut xs: usize) -> Option<Base> {
        loop {
            if let Some(fixed) = self.fixed_list(xs) {
                return Some(fixed);
            }
            let writer = self.list_writer(xs)?;
            let Step::List(step) = &self.steps[writer.builder()?] else {
                return None;
            };
            match &step.op {
                ListOp::Pack(_) => return self.list_tag(xs),
                ListOp::Texts(_) => return Some(Base::Str),
                ListOp::Alias(src) if matches!(writer, Writer::View(_)) && *src < xs => xs = *src,
                _ => return None,
            }
        }
    }

    pub(super) fn list_index(&mut self, xs: usize, key: Expr) -> Data {
        let key = self.slot(key);
        Data::Inferred(
            self.element(ListOp::Read(xs, key), Expr::Read(xs + 1)),
            self.element_key(xs),
        )
    }

    pub(super) fn list_step(&mut self, xs: usize, key: Expr) -> Data {
        let key = self.slot(key);
        Data::Inferred(
            self.element(ListOp::Walk(xs, key), Expr::Read(xs + 1)),
            self.element_key(xs),
        )
    }

    pub(super) fn list_length(&mut self, xs: usize) -> Expr {
        self.element(ListOp::Length(xs), Expr::Literal(Value::Num(0.into())))
    }

    pub(super) fn list_end(&mut self, xs: usize) -> Expr {
        let len = self.list_length(xs);
        // The traversal fixes the length before entering the loop. Save
        // its inclusive bound there too, including -1 for the empty list.
        let last = Expr::Binary(
            Op::Sub,
            Box::new(len),
            Box::new(Expr::Literal(Value::Num(1.into()))),
        );
        self.push(last, Event::Private)
    }

    pub(super) fn show_columns(&mut self, columns: &Columns, mode: product::Rendering) -> Expr {
        self.element(
            ListOp::ShowRows(columns.slots.clone(), columns.shape.clone(), mode),
            product::text(""),
        )
    }

    // An unpinned literal [] can be instantiated independently at
    // each use. Never expand a computed list that happens to be empty.
    pub(super) fn align_columns(&mut self, a: &mut Data, b: &mut Data) {
        self.align_selected_columns(a, b, None);
    }

    pub(super) fn align_selected_columns(
        &mut self,
        a: &mut Data,
        b: &mut Data,
        branch: Option<usize>,
    ) {
        match (&mut *a, &mut *b) {
            (Data::Sequence(i), Data::Columns(xs)) if self.unpinned_empty(*i) => {
                *a = self.empty_columns(xs.shape.clone());
            }
            (Data::Columns(xs), Data::Sequence(i)) if self.unpinned_empty(*i) => {
                *b = self.empty_columns(xs.shape.clone());
            }
            (Data::Columns(x), Data::Columns(y)) if x.shape != y.shape => {
                let _ = Columns::align(self, x, y, branch);
            }
            _ => (),
        }
    }

    // Snapshots use fixed register layouts. Instantiate an unpinned
    // empty only at a solved occurrence, before a loop or a call.
    pub(super) fn plan_empty(&mut self, value: &mut Data, site: &Node) {
        if let Data::Sequence(i) = value
            && !self.decisions.column_plans.is_empty()
            && self.general_empty(*i)
            && let Some(shape) = self
                .decisions
                .column_plans
                .get(site)
                .and_then(rows::ColumnPlan::item)
        {
            *value = self.empty_columns(shape);
        }
    }

    pub(super) fn empty_columns(&mut self, shape: RowShape) -> Data {
        let slots = (0..shape.width())
            .map(|_| self.emit_list(ListOp::Pack(Vec::new()), center(&[])))
            .collect();
        Data::Columns(Columns { shape, slots })
    }

    pub(super) fn list_show(&mut self, xs: usize, debug: bool) -> Expr {
        self.element(ListOp::Show(xs, debug), product::text(""))
    }

    pub(super) fn list_update(
        &mut self,
        source: usize,
        key: Expr,
        v: Data,
        site: &Node,
    ) -> Check<()> {
        let e = self.scalar_input(v, site).scalar(site)?.1;
        let item = self.slot(e);
        let index = self.slot(key);
        self.weak.replacements.push((item, source));
        self.steps.push(Step::List(Box::new(Instruction {
            to: source,
            cast: None,
            op: ListOp::Replace {
                source,
                index,
                item,
                widen: None,
            },
        })));
        Ok(())
    }
}

pub(super) fn ascribe(init: Expr, cast: Option<Base>) -> Expr {
    match cast {
        Some(target) => Expr::Ascribe(Union::atom(target), Box::new(init)),
        None => init,
    }
}

// The same join used for handler exits. Empty packs start at never.
// None of these type-only initializers emits a runtime Eval step.
pub(super) fn center(ids: &[usize]) -> Expr {
    let Some((&first, rest)) = ids.split_first() else {
        return Expr::Index(
            ListSpan { start: 0, count: 0 },
            Box::new(Expr::Literal(Value::Num(0.into()))),
        );
    };
    let start = Expr::Read(first + 1);
    if rest.is_empty() {
        return start;
    }
    let rows = rest
        .iter()
        .map(|i| (Expr::Literal(Value::Bit(false)), Expr::Read(i + 1)))
        .collect();
    Expr::Select(rows, Box::new(start))
}
