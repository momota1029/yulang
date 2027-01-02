//! Keep product layout at specialization time. Runtime slots contain
//! only the leaves. Record patterns evaluate missing defaults left to right.
use super::super::aliases::atomic;
use super::*;

#[derive(Clone, Copy, PartialEq)]
enum BindingSite {
    // Only the outermost formal can introduce an annotation variable.
    Formal,
    CheckedEnumFormal,
    Value,
    // Other consumers (for, queue and case) have separate matching rules.
    MatchProjection,
}

#[derive(Clone, Copy)]
pub(super) enum AnnotationTarget<'a> {
    Scalar(Base),
    Structure(&'a str),
}

#[derive(Clone, Copy)]
enum NameSource<'a> {
    // The early path has not yet checked transparent record aliases.
    Bare(&'a Node),
    Named(&'a Node),
    StandardStr(&'a Node),
}

// In a type field the lexer includes the optional marker in the
// identifier. Term names ending in '?' are otherwise left untouched.
pub(super) fn field_name(field: &Node) -> Check<(String, bool)> {
    let mut name = identifier(field)?;
    let optional = field.kind() == K::TypeRecordField && name.ends_with('?');
    if optional {
        name.pop();
    }
    Ok((name, optional))
}

enum Named {
    Member(Data),
    Other(Data),
}

// The written name covers only a part of the value at its boundary.
fn annotation_component(ty: &Node) -> bool {
    ty.ancestors()
        .skip(1)
        .take_while(|n| {
            matches!(
                n.kind(),
                K::TypeExpression
                    | K::ParenthesizedTypeGroup
                    | K::TypeApplyArgument
                    | K::NamedRecordType
                    | K::TypeRecordField
                    | K::StructField
                    | K::EnumVariant
            )
        })
        .any(|n| match n.kind() {
            K::TypeExpression => false,
            K::ParenthesizedTypeGroup => comma(&n),
            _ => true,
        })
}

// A bare variable in a parameter header is a binder. A callback,
// computation or applied type has its own annotation to check.
pub(super) fn parameter_variable(ty: &Node) -> Option<String> {
    if !super::super::has_children(ty, []) {
        return None;
    }
    value_variable(ty)
}

// A named value component can be preceded by a single computation row.
// Only the value name is shared. Each argument keeps its own row (§4.2).
pub(super) fn value_variable(ty: &Node) -> Option<String> {
    let green = ty.green();
    let mut parts = green.children().filter_map(|c| c.into_node()).peekable();
    parts.next_if(|p| p.kind() == K::BracketRow.into());
    if parts.next().is_some() || spellings(&green).next()?.0 != K::SigilIdentifier {
        return None;
    }
    super::super::acts::variable(ty).ok()
}

pub(super) fn open_argument(item: &Node) -> Option<Option<String>> {
    if let Some(key) = parameter_variable(item) {
        return Some(Some(key));
    }
    (super::super::has_children(item, []) && plain_identifier(item)? == "_").then_some(None)
}

// An annotation may fix a chain of standard containers while leaving
// one shared value variable at the leaf. Preserve the declaration
// sites for qualified names and the distinction between list and array.
pub(super) enum Collection {
    List(Node),
    Opt(Node),
}

impl Driver<'_> {
    pub(super) fn open_collection(&self, ty: &Node) -> Option<(Vec<Collection>, Option<String>)> {
        let (path, key, _) = self.open_collection_with_site(ty)?;
        Some((path, key))
    }

    fn open_collection_with_site(
        &self,
        ty: &Node,
    ) -> Option<(Vec<Collection>, Option<String>, Node)> {
        if ty.first_child().is_none_or(|t| t.kind() == K::BracketRow) {
            return None;
        }
        let mut path = Vec::new();
        let mut t = ty.clone();
        loop {
            let arg = if kinds::standard_list_head(self, &t) {
                let arg = self.annotation_list_argument(&t).ok()?;
                path.push(Collection::List(t));
                one(&arg, K::TypeExpression).ok()?
            } else {
                let arg = self.option_column_argument(&t)?;
                path.push(Collection::Opt(t));
                arg
            };
            t = lists::ungroup_element(arg).ok()?;
            if let Some(key) = open_argument(&t) {
                return Some((path, key, t));
            }
        }
    }

    // The declaration fixed all inner demands. Retain the actual
    // representation of each caller's open leaf at specialization.
    pub(super) fn checked_collection(
        &mut self,
        arg: Data,
        path: &[Collection],
        site: &Node,
    ) -> Check<Data> {
        if matches!(arg, Data::Never(_)) {
            return Ok(arg);
        }
        match path.first() {
            Some(Collection::Opt(_)) => {
                let [just, _] = self.lib.option_tags().ok_or_else(|| mismatch(site))?;
                self.all_tags(&arg, |t| matches!(t, Tag::Enum(k) if k.owner == just.owner))
                    .then_some(arg)
                    .ok_or_else(|| mismatch(site))
            }
            Some(Collection::List(_)) => {
                let arg = self.list_input(arg);
                arg.is_sequence()
                    .then_some(arg)
                    .ok_or_else(|| mismatch(site))
            }
            None => Err(mismatch(site)),
        }
    }

    pub(super) fn annotation_open_list(&self, ty: &Node) -> Option<Option<String>> {
        if ty
            .first_child()
            .is_some_and(|node| node.kind() == K::BracketRow)
        {
            return None;
        }
        self.open_element_center(ty)
    }

    // Keep the original AST for lexical head resolution. A checked
    // result may still carry its separately checked leading effect row.
    fn open_element_center(&self, ty: &Node) -> Option<Option<String>> {
        let arg = self.annotation_list_argument(ty).ok()?;
        let item = lists::ungroup_element(one(&arg, K::TypeExpression).ok()?).ok()?;
        open_argument(&item)
    }

    fn open_dense_result(&self, ty: &Node) -> Option<bool> {
        let matrix = dense::matrix_head(ty)?;
        self.open_element_center(ty)?;
        Some(matrix)
    }

    pub(super) fn standard_str_annotation(&self, ty: &Node) -> bool {
        self.standard_type_path(ty, ["text", "str", "str"], false)
    }

    pub(super) fn reference_annotation(
        &self,
        ty: &Node,
    ) -> Option<(Option<String>, Node, references::Center)> {
        self.reference_annotation_payload(ty, false)
    }

    // This mode is only used for the value part of a written call result.
    // Keep the original node: lexical resolution and the solved check use it.
    pub(super) fn reference_result_annotation(
        &self,
        ty: &Node,
    ) -> Option<(Node, references::Center)> {
        self.reference_annotation_payload(ty, true)
            .map(|(_, node, base)| (node, base))
    }

    // The local checker recognizes only a row hole and either an inferred
    // center or an explicitly closed tuple of scalar centers.
    pub(super) fn local_reference_contents(&self, ty: &Node) -> Option<Option<(Node, Rc<[Base]>)>> {
        let (row, value) = self.reference_annotation_arguments(ty, false)?;
        if open_argument(&row) != Some(None) {
            return None;
        }
        if open_argument(&value) == Some(None) {
            return Some(None);
        }
        let bases = self.reference_tuple(&value)?;
        Some(Some((value, bases)))
    }

    fn reference_tuple(&self, value: &Node) -> Option<Rc<[Base]>> {
        let group = one(value, K::ParenthesizedTypeGroup).ok()?;
        if !comma(&group) || group.first_child().is_none() {
            return None;
        }
        let bases = group
            .children()
            .map(|component| {
                let component = lists::ungroup_element(component).ok()?;
                self.resolved_scalar_center(&component)
            })
            .collect::<Option<Vec<_>>>()?;
        Some(bases.into())
    }

    fn reference_annotation_payload(
        &self,
        ty: &Node,
        after_result_row: bool,
    ) -> Option<(Option<String>, Node, references::Center)> {
        let (row, value) = self.reference_annotation_arguments(ty, after_result_row)?;
        let key = open_argument(&row)?;
        let contents = self.reference_contents(&value, 0)?;
        Some((key, value, contents))
    }

    pub(super) fn reference_contents(
        &self,
        value: &Node,
        depth: usize,
    ) -> Option<references::Center> {
        use references::Center;
        if depth > 128 {
            return None;
        }
        let group = transparent_type_group(value, false);
        let value = group.as_ref().unwrap_or(value);
        let declared = self.types_at(value).aliases.plain_at(value);
        let value = declared.as_ref().unwrap_or(value);
        // Only the resolved standard head supplies a sequence center.
        // A lexical declaration with the same spelling has its own identity.
        if kinds::standard_list_head(self, value) {
            let arg = self.annotation_list_argument(value).ok()?;
            let item = lists::ungroup_element(one(&arg, K::TypeExpression).ok()?).ok()?;
            let kind = match identifier(value).ok()?.as_str() {
                "array" => arrays::Container::Array,
                "list" | "std" => arrays::Container::List,
                _ => return None,
            };
            return Some(Center::Sequence(
                kind,
                Rc::new(self.reference_contents(&item, depth + 1)?),
            ));
        }
        if let Some(bases) = self.reference_tuple(value) {
            return Some(Center::FlatTuple(bases));
        }
        self.resolved_scalar_center(value).map(Center::Scalar)
    }

    pub(super) fn resolved_scalar_center(&self, value: &Node) -> Option<Base> {
        if self.standard_str_annotation(value) {
            return Some(Base::Str);
        }
        if !atomic(value) || !has_tokens(value, [K::Identifier]) {
            return None;
        }
        let name = identifier_text(value).ok()?;
        let scope = self.types_at(value);
        if super::super::aliases::has_path(value) {
            return scope.aliases.primitive_at(value, &name);
        }
        // A resolved scalar alias is allowed; a non-scalar declaration
        // must never become a builtin just because its spelling matches.
        if let Some(base) = scope.aliases.linked_scalar_name(value, &name) {
            return Base::from_name(base);
        }
        if scope.declared_type(&name) || self.declared_structure(value).is_some() {
            return None;
        }
        Base::from_name(scope.aliases.scalar_endpoint_at(value, &name).ok()??)
    }

    pub(super) fn reference_annotation_arguments(
        &self,
        ty: &Node,
        after_result_row: bool,
    ) -> Option<(Node, Node)> {
        self.reference_argument_prefix(ty, after_result_row, false)
    }

    pub(super) fn reference_argument_prefix(
        &self,
        ty: &Node,
        after_result_row: bool,
        allow_arrow: bool,
    ) -> Option<(Node, Node)> {
        // Regardless of qualification or an initial effect row, a
        // reference needs exactly these last two arguments. Reject a
        // missing one before repeating the name and import lookups.
        let green = ty.green();
        let mut suffix = green
            .children()
            .rev()
            .filter_map(rowan::NodeOrToken::into_node)
            .peekable();
        if allow_arrow {
            suffix.next_if(|n| n.kind() == K::TypeArrowTail.into());
        }
        if !suffix
            .take(2)
            .map(|n| n.kind())
            .eq([K::TypeApplyArgument.into(); 2])
        {
            return None;
        }
        let name = identifier_text(ty).ok()?;
        let mut parts = ty.children().peekable();
        if after_result_row {
            if !has_tokens(ty, [K::Identifier]) {
                return None;
            }
            parts.next_if(|part| part.kind() == K::BracketRow)?;
        }
        let imported = self.link.is_some_and(|link| link.reference_annotation(ty));
        if let Some(first) = parts.next_if(|part| part.kind() == K::TypePathTail) {
            let tails = std::iter::from_fn(|| parts.next_if(|part| part.kind() == K::TypePathTail));
            let (module, last) = linked::member(name.into_owned(), first, tails).ok()?;
            if !imported
                && (self.link.is_some_and(|link| link.shadows_standard_type(ty))
                    || !self
                        .lib
                        .reference_export(&module, &identifier_text(&last).ok()?))
            {
                return None;
            }
        } else if !imported {
            if name != "ref" {
                return None;
            }
            // The implicit prelude name loses to a resolved lexical
            // type declaration, just as its constructor does. A flat
            // source may lack linked annotation entries; its actual
            // declaration table is local to the source, not a bundled
            // library annotation with the same written spelling.
            let scope = self.types_at(ty);
            if self.link.is_some_and(|link| {
                link.applied_structure_annotation(ty).is_some()
                    || allow_arrow && link.shadows_standard_type(ty)
                    || link.flat
                        && matches!(link.source_of(ty), Some(None))
                        && self.shapes.contains_key("ref")
            }) || self.bundled.annotation("ref", ty) != "ref"
                || scope.owner("ref").is_some()
                || scope.aliases.contains_at(ty, "ref")
            {
                return None;
            }
        }
        let (Some(row), Some(value)) = (parts.next(), parts.next()) else {
            return None;
        };
        if allow_arrow {
            parts.next_if(|part| part.kind() == K::TypeArrowTail);
        }
        if parts.next().is_some()
            || row.kind() != K::TypeApplyArgument
            || value.kind() != K::TypeApplyArgument
        {
            return None;
        }
        let row = one(&row, K::TypeExpression).ok()?;
        let value = lists::ungroup_element(one(&value, K::TypeExpression).ok()?).ok()?;
        Some((row, value))
    }
}

pub(super) fn comma(n: &Node) -> bool {
    spellings(&n.green()).any(|(_, word)| word == ",")
}

// Shape probes do not need parent pointers or source locations. Only
// construct a cursor for a block that the caller will actually consume.
pub(in super::super) fn record_literal(n: &Node) -> bool {
    let green = n.green();
    let mut items = green
        .children()
        .filter_map(|child| child.into_node())
        .peekable();
    items.peek().is_none()
        || items.any(|item| {
            item.kind() == K::RecordExpressionSpreadItem.into()
                || item.kind() == K::BlockStatementSeparator.into()
                    && spellings(item).any(|(_, word)| word == ",")
        })
}

pub(super) fn argument_record(arg: &Node) -> Option<Node> {
    if arg.kind() == K::BracedStatementBlockExpression {
        return Some(arg.clone());
    }
    let green = arg.green();
    let mut children = green.children().filter_map(|child| child.into_node());
    let block = children.next()?;
    if block.kind() != K::BracedStatementBlockExpression.into() || children.next().is_some() {
        return None;
    }
    // A colon can also end a call like `scope scale(2,3): ...`. Only
    // recognize the field shorthand when every head matches record_field.
    for stmt in block.children().filter_map(|child| child.into_node()) {
        if stmt.kind() == K::BlockStatementSeparator.into() {
            continue;
        }
        let mut parts = stmt.children().filter_map(|child| child.into_node());
        let chain = parts.next()?;
        if chain.kind() != K::OperatorChain.into()
            || parts.next().is_some()
            || !chain
                .children()
                .filter_map(|child| child.into_node())
                .map(|node| node.kind())
                .eq([
                    K::IdentifierExpression.into(),
                    K::ColonApplicationTail.into(),
                ])
        {
            return None;
        }
    }
    arg.first_child()
}

pub(super) type Entry = (Option<String>, Node);

// A missing key denotes a spread. Both passes must evaluate a hidden
// field's expression before applying the left-biased merge (§4.3).
pub(super) fn entry(stmt: &Node) -> Check<Entry> {
    if stmt.kind() == K::RecordExpressionSpreadItem {
        return Ok((None, one(stmt, K::OperatorChain)?));
    }
    let (name, rhs) = record_field(&one(stmt, K::OperatorChain)?)?;
    Ok((Some(name), rhs))
}

fn record_field(chain: &Node) -> Check<(String, Node)> {
    if let Ok(id) = one(chain, K::IdentifierExpression) {
        return Ok((identifier(&id)?, id));
    }
    let [id, tail] =
        super::super::children(chain, [K::IdentifierExpression, K::ColonApplicationTail])?;
    Ok((identifier(&id)?, single(&tail)?))
}

pub(super) struct ProjectionEntry {
    pub label: Option<String>,
    pub member: String,
    pub site: Node,
    pub call: Option<Node>,
}

pub(super) fn structural_projection(tail: &Node) -> bool {
    matches!(
        tail.kind(),
        K::ProjectionTupleTail | K::ProjectionRecordTail
    )
}

// §4.4. The documented sugar selects a member of one stored receiver.
// Retain the real selector and call nodes for lookup and diagnostics.
pub(super) fn projection_entries(tail: &Node) -> Check<Vec<ProjectionEntry>> {
    let tuple = tail.kind() == K::ProjectionTupleTail;
    if tuple && tail.children().count() == 1 && !comma(tail) {
        return Err(unsupported(tail));
    }
    tail.children()
        .map(|item| {
            if item.kind() != K::OperatorChain {
                return Err(unsupported(tail));
            }
            let (label, selector) = if tuple {
                (None, item)
            } else {
                let (label, selector) = record_field(&item).map_err(|_| unsupported(tail))?;
                (Some(label), selector)
            };
            let (site, call) = if selector.kind() == K::IdentifierExpression {
                (selector, None)
            } else if selector.kind() == K::OperatorChain {
                let mut parts = selector.children();
                let site = parts.next().ok_or_else(|| unsupported(tail))?;
                let call = parts.next();
                if parts.next().is_some() || call.as_ref().is_some_and(|n| n.kind() != K::CallTail)
                {
                    return Err(unsupported(tail));
                }
                (site, call)
            } else {
                return Err(unsupported(tail));
            };
            if site.kind() != K::IdentifierExpression {
                return Err(unsupported(tail));
            }
            if !has_tokens(&site, [K::Identifier]) {
                return Err(unsupported(tail));
            }
            let member = identifier(&site)?;
            Ok(ProjectionEntry {
                label,
                member,
                site,
                call,
            })
        })
        .collect()
}

pub(super) fn index(field: &Node) -> Option<usize> {
    spellings(&field.green())
        .find_map(|(kind, word)| (kind == K::Integer).then_some(word))?
        .parse()
        .ok()
}

impl Data {
    pub(super) fn optional(flag: Data, value: Data) -> Self {
        Self::Optional(Rc::new((flag, value)))
    }

    pub(super) fn unit() -> Self {
        Self::Tuple(Rc::from([]))
    }
    pub(super) fn literal(v: Value) -> Self {
        Self::Scalar(v.kind(), Expr::Literal(v))
    }
    pub(super) fn scalar_tag(&self) -> registers::ScalarTag {
        match self {
            Self::Scalar(b, _) => registers::ScalarTag::Exact(*b),
            _ => registers::ScalarTag::Upper(self.upper_tag()),
        }
    }

    // The value to store when a recursive edge reaches this frame slot.
    // An ascription constrains the payload in the checked image. It is
    // not an assumption about the source type.
    pub(super) fn reentry(&self, arg: &Data) -> Option<Data> {
        let (slot, tag) = (self.scalar_tag(), arg.scalar_tag());
        if slot.accepts(tag) {
            return Some(arg.clone());
        }
        match (slot.completes(tag), arg) {
            (Some(b), Self::Inferred(e, None)) => Some(Self::Scalar(
                b,
                Expr::Ascribe(Union::atom(b), Box::new(e.clone())),
            )),
            _ => None,
        }
    }

    pub(super) fn upper_tag(&self) -> Option<Base> {
        match self {
            Self::Scalar(b, _) => Some(*b),
            Self::Inferred(_, bound) => *bound,
            _ => None,
        }
    }

    // Resolve by the static tag, converting only a use which needs
    // a concrete representation. Displaying the original stays lazy.
    pub(super) fn represented(self) -> Self {
        match self {
            Self::Inferred(e, Some(b)) => {
                Self::Scalar(b, Expr::Ascribe(Union::atom(b), Box::new(e)))
            }
            other => other,
        }
    }

    pub(super) fn require(self, kind: Base, site: &Node) -> Check<Expr> {
        match self {
            Self::Scalar(b, e) if b == kind => Ok(e),
            Self::Never(None) => Ok(lists::center(&[])),
            Self::Inferred(e, _) | Self::Never(Some(e)) => {
                Ok(Expr::Ascribe(Union::atom(kind), Box::new(e)))
            }
            _ => Err(mismatch(site)),
        }
    }

    pub(super) fn scalar(self, site: &Node) -> Check<(Option<Base>, Expr)> {
        match self {
            Self::Scalar(b, e) => Ok((Some(b), e)),
            Self::Inferred(e, _) | Self::Never(Some(e)) => Ok((None, e)),
            // A nonresumable operation has no reply register. Its dead
            // scalar uses impose the same empty union as an empty span.
            Self::Never(None) => Ok((None, lists::center(&[]))),
            _ => Err(mismatch(site)),
        }
    }

    pub(super) fn nominal(&self) -> Option<&str> {
        Some(match self {
            Self::Scalar(b, _) => b.name(),
            Self::Record(Some(n), _) => n.as_str(),
            _ => return None,
        })
    }
}

pub(super) fn text(s: &str) -> Expr {
    Expr::Literal(Value::Text(s.into()))
}
pub(super) fn append(l: Expr, r: Expr) -> Expr {
    Expr::Binary(Op::Append, Box::new(l), Box::new(r))
}

pub(super) fn join(mut parts: std::vec::IntoIter<Expr>) -> Expr {
    fn loop_join(it: &mut std::vec::IntoIter<Expr>, n: usize) -> Expr {
        if n == 0 {
            return text("");
        }
        if n == 1 {
            return it.next().unwrap();
        }
        append(loop_join(it, n / 2), loop_join(it, n - n / 2))
    }
    let n = parts.len();
    loop_join(&mut parts, n)
}

pub(super) use crate::recursive::branch::lists::Rendering;

pub(super) fn transparent_type_group(outer: &Node, row_already_checked: bool) -> Option<Node> {
    if !has_tokens(outer, []) {
        return None;
    }
    let mut parts = outer.children().peekable();
    if row_already_checked {
        parts.next_if(|part| part.kind() == K::BracketRow);
    }
    let group = parts.next()?;
    if parts.next().is_some() || group.kind() != K::ParenthesizedTypeGroup || comma(&group) {
        return None;
    }
    let mut inner = one(&group, K::TypeExpression).ok()?;
    while has_tokens(&inner, []) {
        if rows::annotation(&inner).is_some() {
            return None;
        }
        let Ok(group) = one(&inner, K::ParenthesizedTypeGroup) else {
            break;
        };
        if comma(&group) {
            break;
        }
        let Ok(next) = one(&group, K::TypeExpression) else {
            break;
        };
        inner = next;
    }
    rows::annotation(&inner).is_none().then_some(inner)
}

// The result's leading row is checked independently of its value shape.
// Match only a directly written named product here; parentheses, arrows,
// application and all other annotations keep their existing paths.
pub(super) fn named_record_after_row(ty: &Node) -> Option<Node> {
    if !has_tokens(ty, []) {
        return None;
    }
    let [_, record] = super::super::children(ty, [K::BracketRow, K::NamedRecordType]).ok()?;
    Some(record)
}

pub(super) enum QuotedRecord<'a> {
    Via(&'a Data),
    Direct(RecordForm<'a>),
}

pub(super) enum RecordForm<'a> {
    Path(&'a Fields),
    Declared {
        name: &'a str,
        fields: &'a Fields,
        shape: Rc<attached::Shape>,
    },
}

impl Driver<'_> {
    // Follow the enclosing type's written fields without consulting the
    // solved value or the old contents. Alias nodes retain declaration scope.
    pub(super) fn required_written_field(&self, ty: &Node, path: &[Node]) -> Option<Node> {
        path.first()?;
        let record = |ty: &Node| {
            if ty.kind() == K::NamedRecordType {
                return Some(ty.clone());
            }
            let inner = transparent_type_group(ty, false);
            let ty = inner.as_ref().unwrap_or(ty);
            self.types_at(ty)
                .aliases
                .record(ty, false)
                .or_else(|| one(ty, K::NamedRecordType).ok())
        };
        let mut ty = ty.clone();
        for step in path {
            if step.kind() == K::IndexTail {
                let declared = self.declared_column(&ty);
                let arg = self
                    .annotation_list_argument(declared.as_ref().unwrap_or(&ty))
                    .ok()?;
                ty = lists::ungroup_element(one(&arg, K::TypeExpression).ok()?).ok()?;
                continue;
            }
            let key = identifier(step).ok()?;
            let column = record(&ty)?.children().find(|column| {
                column.kind() == K::TypeRecordField
                    && field_name(column).is_ok_and(|(name, optional)| name == key && !optional)
            })?;
            let written = one(&column, K::TypeExpression).ok()?;
            ty = transparent_type_group(&written, false).unwrap_or(written);
        }
        Some(ty)
    }

    pub(super) fn quoted_record<'a>(
        &self,
        value: &'a Data,
        site: &Node,
        mode: Rendering,
    ) -> Check<Option<QuotedRecord<'a>>> {
        let Data::Record(Some(owner), fields) = value else {
            return Ok(None);
        };
        if mode == Rendering::Display {
            return Ok(None);
        }
        if owner == text::PATH {
            return Ok(Some(QuotedRecord::Direct(RecordForm::Path(fields))));
        }
        if !self.bundled.visible(owner, site) {
            return Ok(None);
        }
        let shape = self
            .shapes
            .get(owner)
            .ok_or_else(|| unsupported(site))?
            .clone();
        if let Some(attached::DebugPlan::Via(key)) = self
            .attached
            .layouts
            .get(owner)
            .and_then(|l| l.debug.as_ref())
        {
            return Ok(Some(QuotedRecord::Via(&fields[key])));
        }
        Ok(Some(QuotedRecord::Direct(RecordForm::Declared {
            name: owner.rsplit("::").next().unwrap(),
            fields,
            shape,
        })))
    }

    // Return the visible space together with the representation that
    // produces it. Constructors can then choose their own separators
    // without classifying records by name or inspecting rendered text.
    pub(super) fn render_record_form(
        &mut self,
        form: RecordForm<'_>,
        site: &Node,
        mode: Rendering,
    ) -> Check<(Expr, bool)> {
        match form {
            RecordForm::Path(fields) => {
                let path = self.path_text(fields, site)?;
                Ok((self.render(&path, site, mode)?, false))
            }
            RecordForm::Declared {
                name,
                fields,
                shape,
            } if shape.positional => {
                let mut parts = vec![text(&format!("{name}("))];
                for (i, (key, _)) in shape.ordered.iter().enumerate() {
                    if i > 0 {
                        parts.push(text(", "));
                    }
                    parts.push(self.render(&fields[key], site, mode)?);
                }
                parts.push(text(")"));
                Ok((join(parts.into_iter()), false))
            }
            RecordForm::Declared {
                name,
                fields,
                shape,
            } => {
                let shown = self.render_record(
                    Some(name),
                    fields,
                    shape.ordered.iter().map(|(label, _)| label),
                    site,
                    mode,
                )?;
                Ok((shown, true))
            }
        }
    }

    pub(super) fn render(&mut self, value: &Data, site: &Node, mode: Rendering) -> Check<Expr> {
        if mode == Rendering::Display
            && let Data::Record(Some(owner), _) = value
            && let Some(signature) = self.attached.display_for(owner).cloned()
        {
            return self.display_record(value, signature, site);
        }
        if mode == Rendering::Display
            && self.attached.standard_display
            && let Some(facts) = &mut self.cps
        {
            facts.display(site, self.bundled.in_console(site), None);
        }
        if let Some(record) = self.quoted_record(value, site, mode)? {
            return match record {
                QuotedRecord::Via(field) => self.render(field, site, mode),
                QuotedRecord::Direct(form) => self
                    .render_record_form(form, site, mode)
                    .map(|(shown, _)| shown),
            };
        }
        let quoted = mode != Rendering::Display;
        match value {
            Data::Variant(i, _) if self.renderable_tree(*i) => {
                self.show_constructor(value, site, mode, &mut Vec::new())
            }
            Data::Variant(i, origin) => {
                let text = self.dispatch_variant(*i, origin.clone(), site, |d, v| {
                    let e = d.render(&v, site, mode)?;
                    Ok(d.store(Base::Str, e))
                })?;
                text.require(Base::Str, site)
            }
            Data::Choice(i) => self.render_choice(*i, site, mode),
            Data::Range(r) => self.render(&self.range_value(r, site)?, site, mode),
            Data::Symbol(..) | Data::ListView(_) => {
                self.show_constructor(value, site, mode, &mut Vec::new())
            }
            Data::Columns(cols) if cols.shape.renderable(mode) => Ok(self.show_columns(cols, mode)),
            Data::Columns(_) => Err(unsupported(site)),
            Data::Dense(value) => Ok(self.show_dense(*value, mode)),
            Data::Sequence(i) => Ok(self.list_show(*i, quoted)),
            Data::Segments(_) => self.render_segments(value, site, mode),
            Data::Pending(i) => {
                // Layout resolution may still select a scalar. In that case
                // quote a nested string exactly as for a known scalar.
                let scalar = self.render(&Data::Inferred(Expr::Read(*i + 1), None), site, mode)?;
                Ok(self.delayed_show(*i, quoted, scalar))
            }
            Data::Never(_) => Ok(text("")),
            Data::Handler(_, Some(_)) => Err(error(site, Cause::Arity)),
            // Root/debug observation must not invoke a closure or inspect
            // its captured values. Keep ordinary Display resolution separate.
            Data::Function(_)
            | Data::Lambda(..)
            | Data::Partial(_)
            | Data::Closure(_)
            | Data::ReferenceGet(_)
            | Data::ReferenceRun(_)
                if mode == Rendering::Debug =>
            {
                Ok(text("<closure>"))
            }
            Data::Scalar(Base::Str, e) | Data::Inferred(e, _) if quoted => {
                use crate::recursive::branch::format::{Format, Kind};
                if let Expr::Literal(Value::Text(s)) = e {
                    return Ok(text(&format!("{s:?}")));
                }
                let spec = Format {
                    kind: Kind::Debug,
                    ..Default::default()
                };
                Ok(Expr::Format(Box::new(spec), Box::new(e.clone())))
            }
            Data::Scalar(Base::Str, e) => Ok(e.clone()),
            Data::Scalar(_, e) | Data::Inferred(e, _) => Ok(Expr::Display(Box::new(e.clone()))),
            Data::Record(Some(owner), fields)
                if owner == text::CHAR && mode == Rendering::Display =>
            {
                self.render(&fields["text"], site, mode)
            }
            Data::Record(Some(owner), _) if mode == Rendering::Display => {
                Err(Diagnostic::missing_display(site, owner))
            }
            Data::Record(None, fields) => {
                let mode = if quoted { mode } else { Rendering::Argument };
                let mut labels = fields.keys().collect::<Vec<_>>();
                labels.sort_unstable();
                self.render_record(None, fields, labels, site, mode)
            }
            Data::Tuple(_) | Data::List(_) => {
                let xs = value.elements();
                let (left, right) = if matches!(value, Data::List(_)) {
                    ("[", "]")
                } else {
                    ("(", ")")
                };
                let mut parts = vec![text(left)];
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        parts.push(text(", "))
                    }
                    parts.push(self.render(x, site, mode)?);
                }
                if xs.len() == 1 && matches!(value, Data::Tuple(_)) {
                    parts.push(text(","));
                }
                parts.push(text(right));
                Ok(join(parts.into_iter()))
            }
            _ => Err(unsupported(site)),
        }
    }

    pub(super) fn render_record<'a>(
        &mut self,
        name: Option<&str>,
        fields: &Fields,
        labels: impl IntoIterator<Item = &'a String>,
        site: &Node,
        mode: Rendering,
    ) -> Check<Expr> {
        let mut parts = vec![match name {
            Some(name) => text(&format!("{name} {{ ")),
            None => text("{"),
        }];
        // §7.6. A skipped field contributes neither text nor a comma.
        // The payload can be uninitialized, including nested list reads
        // and constructor dispatch, so guard the render steps as well.
        let mut separator = None;
        for label in labels {
            let prefix = text(&format!("{label}: "));
            let value = match &fields[label] {
                Data::Optional(pair) => match &pair.0 {
                    Data::Scalar(_, Expr::Literal(Value::Bit(false))) => continue,
                    Data::Scalar(_, Expr::Literal(Value::Bit(true))) => &pair.1,
                    flag => {
                        let gate = self.unless(flag.clone(), site)?;
                        let sep = separator.take().unwrap_or_else(|| text(""));
                        let item = self.render(&pair.1, site, mode)?;
                        let shown = append(sep.clone(), append(prefix, item));
                        self.patch(gate);
                        let Step::Unless { test, .. } = self.steps[gate] else {
                            unreachable!()
                        };
                        let choose = |yes, no| {
                            Expr::Branch(
                                Box::new(Expr::Read(test + 1)),
                                Box::new(yes),
                                Box::new(no),
                            )
                        };
                        parts.push(choose(shown, text("")));
                        let next = self.slot(choose(text(", "), sep));
                        separator = Some(Expr::Read(next + 1));
                        continue;
                    }
                },
                value => value,
            };
            if let Some(sep) = separator.replace(text(", ")) {
                parts.push(sep);
            }
            parts.push(prefix);
            parts.push(self.render(value, site, mode)?);
        }
        parts.push(text(if name.is_some() && !fields.is_empty() {
            " }"
        } else {
            "}"
        }));
        Ok(join(parts.into_iter()))
    }

    pub(super) fn record(&mut self, env: &mut Env, site: &Node) -> Check<Data> {
        // Cache the field syntax, never the values. Record entries only
        // as we reach them so a bad later field cannot mask an earlier error.
        let mut fields = Fields::new();
        if self.depth != 0
            && let Some(entries) = self.records.get(site).cloned()
        {
            fields.reserve(entries.len());
            for (name, rhs) in entries.iter() {
                self.record_entry(env, &mut fields, name.clone(), rhs)?;
            }
        } else {
            let mut entries = Vec::new();
            for stmt in site
                .children()
                .filter(|n| n.kind() != K::BlockStatementSeparator)
            {
                let (name, rhs) = entry(&stmt)?;
                if self.depth != 0 {
                    entries.push((name.clone(), rhs.clone()));
                }
                self.record_entry(env, &mut fields, name, &rhs)?;
            }
            if !entries.is_empty() {
                self.records.insert(site.clone(), entries.into());
            }
        }
        Ok(Data::Record(None, Rc::new(fields)))
    }

    fn record_entry(
        &mut self,
        env: &mut Env,
        fields: &mut Fields,
        name: Option<String>,
        rhs: &Node,
    ) -> Check<()> {
        let value = self.expr(env, rhs)?;
        if let Some(name) = name {
            match fields.entry(name) {
                std::collections::hash_map::Entry::Vacant(v) => {
                    v.insert(value);
                }
                std::collections::hash_map::Entry::Occupied(mut v) => {
                    if let Data::Optional(pair) = v.get() {
                        let gate = self.unless(pair.0.clone(), rhs)?;
                        self.patch(gate);
                        let joined = self.merge(gate, pair.1.clone(), value, rhs)?;
                        v.insert(joined);
                    }
                }
            }
        } else if let Data::Record(None, rest) = value {
            for (key, item) in Rc::unwrap_or_clone(rest) {
                fields.entry(key).or_insert(item);
            }
        } else {
            return Err(mismatch(rhs));
        }
        Ok(())
    }

    pub(super) fn construct(&mut self, name: String, arg: Data, site: &Node) -> Check<Data> {
        let shape = self.shapes[&name].clone();
        let Data::Record(None, fields) = arg else {
            let mut keys: Vec<_> = shape.ordered.iter().map(|(key, _)| key.as_str()).collect();
            keys.sort_unstable();
            return Err(arg.incompatible(site, &format!("record {{{}}}", keys.join(", "))));
        };
        let mut fields = Rc::unwrap_or_clone(fields);
        let wider = fields.len() > shape.ordered.len() && shape.named_struct;
        if !wider && fields.len() != shape.ordered.len() {
            return Err(mismatch(site));
        }
        for (label, ty) in &shape.ordered {
            let field = fields.get_mut(label).ok_or_else(|| mismatch(site))?;
            let value = std::mem::replace(field, Data::Never(None));
            *field = self.checked_field(value, ty.as_ref(), site, &shape)?;
        }
        if wider {
            // The argument has already been evaluated by the ordinary record
            // path. Width applies to its value, not to its evaluation.
            fields.retain(|label, _| shape.types.contains_key(label));
        }
        let fields = self.attached.construct_fields(&name, fields);
        Ok(Data::Record(Some(name), fields))
    }

    pub(super) fn checked_field(
        &mut self,
        value: Data,
        ty: Option<&Node>,
        site: &Node,
        shape: &attached::Shape,
    ) -> Check<Data> {
        match ty {
            Some(ty)
                if let Some(arrow) = ty.last_child().filter(|t| t.kind() == K::TypeArrowTail) =>
            {
                self.function_field(value, ty, arrow, site, shape)
            }
            Some(ty) if let Some((path, _)) = shape.collections.get(ty) => {
                self.checked_collection(value, path, site)
            }
            Some(ty) => self.expect_scoped(value, ty, site, false, Some(shape)),
            None => Ok(value),
        }
    }

    pub(super) fn bind(&mut self, env: &mut Env, pat: &Node, arg: Data, site: &Node) -> Check<()> {
        self.bind_pattern(env, pat, arg, site, BindingSite::MatchProjection)
    }

    pub(super) fn bind_value_pattern(
        &mut self,
        env: &mut Env,
        pat: &Node,
        arg: Data,
        site: &Node,
    ) -> Check<()> {
        self.bind_pattern(env, pat, arg, site, BindingSite::Value)
    }

    pub(super) fn bind_argument(
        &mut self,
        env: &mut Env,
        pat: &Node,
        arg: Data,
        site: &Node,
    ) -> Check<()> {
        self.bind_pattern(env, pat, arg, site, BindingSite::Formal)
    }

    // Only a checked, direct named-function header may opt in to the
    // shared enum parameter. Other formals retain their own contracts.
    pub(super) fn bind_checked_enum_argument(
        &mut self,
        env: &mut Env,
        pat: &Node,
        arg: Data,
        site: &Node,
    ) -> Check<()> {
        self.bind_pattern(env, pat, arg, site, BindingSite::CheckedEnumFormal)
    }

    pub(super) fn checked_enum_header(&mut self, arg: Data, ty: &Node, site: &Node) -> Check<Data> {
        let written = self
            .checked_enum_header_type(ty)
            .ok_or_else(|| unsupported(ty))?;
        match arg {
            Data::Never(_) => Ok(arg),
            Data::Choice(i) => self.each_member(i, site, |d, v| d.checked_enum_header(v, ty, site)),
            Data::Symbol(..) | Data::Variant(..) => self.check_tag_type(arg, &written, site, true),
            _ => Err(mismatch(site)),
        }
    }

    pub(super) fn binding_name(&self, first: &Node) -> Check<String> {
        let name = identifier(first)?;
        if matches!(name.as_str(), "true" | "false")
            || self
                .lib
                .exports
                .resolve(first, None)?
                .is_some_and(|key| self.lib.exports.layout(key.owner).1[key.tag].is_none())
        {
            return Err(unsupported(first));
        }
        Ok(name)
    }

    fn bind_pattern(
        &mut self,
        env: &mut Env,
        pat: &Node,
        mut arg: Data,
        site: &Node,
        context: BindingSite,
    ) -> Check<()> {
        if context != BindingSite::MatchProjection
            && let Some(plan) = self.checked_scalar_bindings.get(pat).cloned()
        {
            let checked = self.expect_in(
                arg,
                &plan.ty,
                site,
                matches!(
                    context,
                    BindingSite::Formal | BindingSite::CheckedEnumFormal
                ),
            )?;
            for name in plan.names {
                env.insert(name, checked.clone());
            }
            return Ok(());
        }
        if context != BindingSite::MatchProjection
            && let Some(plan) = self.tuple_binding(pat)?
        {
            if matches!(arg, Data::Never(_)) {
                // The initializer never returns. Still expose the lexical
                // interface in the unreachable suffix, as for a tuple.
                let first = &plan.branches[0];
                for name in first
                    .fields
                    .iter()
                    .flat_map(|p| &p.binders)
                    .chain(&first.aliases)
                {
                    env.insert(name.clone(), arg.clone());
                }
                return Ok(());
            }
            // This is the same ordered choice as a case arm, but the
            // validated binding has no fallthrough. The initializer
            // (or formal argument) has already been evaluated once.
            let selected = self.match_pattern(env, &arg, pat)?;
            if !selected.total || selected.impossible() {
                return Err(unsupported(pat));
            }
            for (name, value) in selected.bindings {
                env.insert(name, value);
            }
            return Ok(());
        }
        let parameter = matches!(
            context,
            BindingSite::Formal | BindingSite::CheckedEnumFormal
        );
        let child_site = if parameter {
            BindingSite::Value
        } else {
            context
        };
        let bindings::BindingShape {
            head: first,
            annotation,
            aliases,
        } = bindings::BindingShape::read(pat)?;
        if let Some(ty) = annotation {
            // An opened parameter variable already has its type from
            // the arrow. A value binding cannot introduce this binder.
            if context == BindingSite::CheckedEnumFormal
                && first.kind() == K::IdentifierPattern
                && self.checked_enum_header_type(&ty).is_some()
            {
                arg = self.checked_enum_header(arg, &ty, site)?;
            } else if parameter
                && matches!(first.kind(), K::IdentifierPattern | K::ListPattern)
                && self.annotation_open_list(&ty).is_some()
            {
                // An open element center leaves the representation intact.
                // Dense operands use their own invariant constructor, including
                // the matrix row packet; a list cannot stand in for either.
                if let Some(matrix) = dense::matrix_head(&ty) {
                    if first.kind() != K::IdentifierPattern {
                        return Err(mismatch(site));
                    }
                    arg = dense::checked_operand(arg, matrix, site)?;
                } else {
                    arg = self.list_input(arg);
                    if !matches!(
                        arg,
                        Data::Sequence(_)
                            | Data::List(_)
                            | Data::Segments(_)
                            | Data::Columns(_)
                            | Data::Never(_)
                    ) && !(first.kind() == K::ListPattern && matches!(arg, Data::Packed(_)))
                    {
                        return Err(mismatch(site));
                    }
                }
            } else if parameter
                && first.kind() == K::IdentifierPattern
                && let Some((path, _)) = self.open_collection(&ty)
            {
                arg = self.checked_collection(arg, &path, site)?;
            } else if parameter
                && first.kind() == K::IdentifierPattern
                && let Some((_, _, base)) = self.reference_annotation(&ty)
                && !matches!(arg, Data::Never(_))
            {
                // A formal is a demand in the caller's arrow. Bundled
                // functions need not have a local initializer graph.
                arg = arg.check_reference_center(self, base, site, &ty)?;
            } else {
                arg = self.expect_in(arg, &ty, site, parameter)?;
            }
        }
        let whole = (!aliases.is_empty()).then(|| arg.clone());
        match first.kind() {
            K::IdentifierPattern => {
                if let Some(name) = references::key(&first) {
                    // A destructured non-returning value cannot produce a
                    // reference, just as a non-returning initializer cannot.
                    // Retain the bottom witness rather than fabricating one.
                    if !arg.is_reference()
                        && !(context != BindingSite::MatchProjection
                            && matches!(arg, Data::Never(_)))
                    {
                        return Err(mismatch(&first));
                    }
                    env.insert(name, arg);
                } else {
                    let name = self.binding_name(&first)?;
                    if name != "_" {
                        env.insert(name, arg);
                    }
                }
            }
            K::ListPattern if context != BindingSite::MatchProjection => {
                let name = self.whole_list_binding_name(&first)?;
                let list = self.list_input(arg);
                if !matches!(
                    list,
                    Data::List(_)
                        | Data::Packed(_)
                        | Data::Sequence(_)
                        | Data::Columns(_)
                        | Data::Never(_)
                ) {
                    return Err(list.incompatible(site, "list"));
                }
                if let Some(name) = name {
                    env.insert(name, list);
                }
            }
            K::ParenthesizedPattern => {
                if !comma(&first)
                    && let Ok(inner) = one(&first, K::Pattern)
                {
                    self.bind_pattern(env, &inner, arg, site, child_site)?;
                } else if matches!(arg, Data::Never(_)) {
                    // A non-returning RHS is below every tuple type. Keep
                    // checking the suffix with bottom at each projection.
                    for child in first.children() {
                        self.bind_pattern(env, &child, arg.clone(), site, child_site)?;
                    }
                } else {
                    let Data::Tuple(items) = arg else {
                        return Err(mismatch(site));
                    };
                    if first.children().count() != items.len() {
                        return Err(error(site, Cause::Arity));
                    }
                    for (child, item) in first.children().zip(items.iter()) {
                        self.bind_pattern(env, &child, item.clone(), site, child_site)?;
                    }
                }
            }
            K::RecordPattern => {
                let fields = match &arg {
                    Data::Record(None, fields) => Some(fields),
                    Data::Never(_) if context != BindingSite::MatchProjection => None,
                    _ => return Err(mismatch(site)),
                };
                for field in first.children() {
                    if field.kind() == K::RecordPatternSpreadItem {
                        self.bind_pattern(
                            env,
                            &one(&field, K::Pattern)?,
                            arg.clone(),
                            site,
                            child_site,
                        )?;
                        continue;
                    }
                    if field.kind() != K::RecordPatternField {
                        return Err(unsupported(&field));
                    }
                    let name = identifier(&field)?;
                    let mut parts = field.children().peekable();
                    let child = parts.next_if(|n| n.kind() == K::Pattern);
                    let default = parts.next_if(|n| n.kind() == K::OperatorChain);
                    if parts.next().is_some() {
                        return Err(unsupported(&field));
                    }
                    let value = if let Some(fields) = fields {
                        self.field_or(env, fields.get(&name), default.as_ref(), &field)?
                            .ok_or_else(|| mismatch(&field))?
                    } else {
                        // A non-returning RHS has no fields, not even absent
                        // ones. Check the remaining bindings with the original
                        // bottom witness; do not enter an initializer.
                        arg.clone()
                    };
                    if matches!(value, Data::Optional(_)) {
                        return Err(mismatch(&field));
                    }
                    if let Some(child) = child {
                        self.bind_pattern(env, &child, value, site, child_site)?;
                    } else if name != "_" {
                        env.insert(name, value);
                    }
                }
            }
            _ => return Err(unsupported(&first)),
        }
        if let Some(whole) = whole {
            for (name, _) in aliases {
                env.insert(name, whole.clone());
            }
        }
        Ok(())
    }

    // Only the absent branch evaluates the default. If absent, the
    // payload may be unwritten and must never be evaluated.
    pub(super) fn field_or(
        &mut self,
        env: &mut Env,
        item: Option<&Data>,
        default: Option<&Node>,
        site: &Node,
    ) -> Check<Option<Data>> {
        let Some(rhs) = default else {
            return Ok(item.cloned());
        };
        let mut output = match item {
            None => self.call_body(env, rhs).map(Some),
            Some(Data::Optional(pair)) => match pair.0 {
                Data::Scalar(_, Expr::Literal(Value::Bit(true))) => Ok(Some(pair.1.clone())),
                Data::Scalar(_, Expr::Literal(Value::Bit(false))) => {
                    self.call_body(env, rhs).map(Some)
                }
                _ => {
                    let gate = self.unless(pair.0.clone(), site)?;
                    let skip = self.steps.len();
                    self.steps.push(Step::Jump(usize::MAX));
                    self.patch(gate);
                    let fallback = self.call_body(env, rhs)?;
                    self.patch(skip);
                    self.merge(gate, pair.1.clone(), fallback, site).map(Some)
                }
            },
            Some(value) => Ok(Some(value.clone())),
        }?;
        if let Some(value) = &mut output {
            self.apply_representation(env, site, value);
        }
        Ok(output)
    }

    // Scalar ascription for a case binder. The subject was evaluated
    // separately; this changes only the arm's own view of that value.
    pub(super) fn case_binding(&mut self, arg: Data, target: Base, site: &Node) -> Check<Data> {
        match arg {
            Data::Scalar(base, _) if base == target => Ok(arg),
            Data::Scalar(base, expr) if base.below(target) => {
                Ok(self.store(target, Expr::Ascribe(Union::atom(target), Box::new(expr))))
            }
            Data::Inferred(..) => Ok(self.store(target, arg.require(target, site)?)),
            Data::Never(_) => Ok(arg),
            _ => Err(mismatch(site)),
        }
    }

    // A transparent alias keeps the meaning of any in its declaration's
    // scope, even when the caller has a different binding for that name.
    pub(super) fn denotes_top(&self, ty: &Node) -> bool {
        let scope = self.types_at(ty);
        scope.top_annotation(ty)
            || scope
                .aliases
                .plain_at(ty)
                .is_some_and(|declared| self.types_at(&declared).top_annotation(&declared))
    }

    pub(super) fn expect(&mut self, arg: Data, ty: &Node, site: &Node) -> Check<Data> {
        self.expect_in(arg, ty, site, false)
    }

    // §4.2. The arrow already binds the named leaves of its signature.
    // Keep that scope through grouping and products, but never introduce
    // a binder in a value ascription. Fixed siblings still convert.
    pub(super) fn expect_in(
        &mut self,
        arg: Data,
        ty: &Node,
        site: &Node,
        header: bool,
    ) -> Check<Data> {
        self.expect_scoped(arg, ty, site, header, None)
    }

    fn expect_scoped(
        &mut self,
        arg: Data,
        ty: &Node,
        site: &Node,
        header: bool,
        owner: Option<&attached::Shape>,
    ) -> Check<Data> {
        // §4.2. A hole can also be one component of a tuple annotation.
        if matches!(arg, Data::Never(_)) {
            return Ok(arg);
        }
        if self.decisions.binding_arrows.contains(ty) {
            return self.bind_checked_arrow(arg, ty, site);
        }
        // Reuse only the resolved target. The current value and boundary
        // still decide membership, conversions and diagnostics.
        let simple = matches!(
            arg,
            Data::Scalar(..) | Data::Inferred(..) | Data::Record(Some(_), _)
        );
        if simple
            && self.casts.is_empty()
            && self.annotations.active
            && let Some(target) = self.annotations.target(ty)
        {
            return self.expect_target(arg, target, ty, site);
        }
        let green = ty.green();
        let bare = green.children().all(|c| c.into_node().is_none());
        let scope = self.types_at(ty);
        if (bare && scope.top_annotation(ty))
            || (header && bare && parameter_variable(ty).is_some())
            || (bare
                && spellings(&green)
                    .next()
                    .is_some_and(|(_, text)| text == "_"))
        {
            return Ok(arg);
        }
        if let Data::Choice(i) = arg {
            return self.each_member(i, site, |d, v| d.expect_scoped(v, ty, site, header, owner));
        }
        if !self.casts.is_empty()
            && self.casts.applied(self.boundary(site))
            && (!bare || arg.nominal().is_none())
            && !ty.children().any(|n| n.kind() == K::TypeArrowTail)
            && let Ok(to) = kinds::Term::read(self, ty)
            && let Some(from) = self.cast_type(&arg, site)
        {
            if matches!(
                to.head,
                kinds::Head::Known(kinds::Constructor::Structure(_))
            ) && !to.args.is_empty()
                && from == to
                && to.concrete()
            {
                self.unconverted(site, annotation_component(ty));
                return Ok(arg);
            }
            if let Some(path) = self.casts.path(self.boundary(site), &from, &to) {
                return self.run_casts(arg, path, annotation_component(ty), site);
            }
        }
        // A grouping does not change the value category. Unwrap before
        // choosing the list, variant or reference checks; tuples keep commas.
        if !bare && let Some(inner) = transparent_type_group(ty, false) {
            return self.expect_scoped(arg, &inner, site, header, owner);
        }
        // A checked signature relates the element center across its
        // inputs and result. Preserve the supplied numeric column; it
        // is not a closed scalar target to convert or pin again.
        if header && let Some(matrix) = self.open_dense_result(ty) {
            return dense::checked_operand(arg, matrix, site);
        }
        if header && let Some((path, _)) = self.open_collection(ty) {
            return self.checked_collection(arg, &path, site);
        }
        if let Some(declared) = scope.aliases.plain_at(ty) {
            // The position of the alias decides how a conversion is
            // recorded. Its declaration only gives the name.
            if atomic(&declared)
                && let Some(owner) = self.declared_structure(&declared)
                && arg.nominal().is_some_and(|name| name != owner)
            {
                return self.convert_named(arg, &owner, annotation_component(ty), site);
            }
            return self.expect(arg, &declared, site);
        }
        if !bare && let Some(tags) = symbols::annotation(ty) {
            return self.expect_symbol(arg, &tags, site);
        }
        if let Some(term) = self.mixed_annotation(ty, header || owner.is_some()) {
            if let Some(owner) = owner
                && term.args.iter().any(|t| match &t.head {
                    kinds::Head::Param(name) => owner.slot(name).is_none(),
                    _ => false,
                })
            {
                return Err(unsupported(ty));
            }
            return self.mixed_fields(arg, &term, ty, site);
        }
        if self.attached.kinds.annotation(self, ty) {
            self.check_application(&arg, ty, site, &mut HashMap::new())?;
            return Ok(arg);
        }
        if scope.aliases.linked_scalar_at(ty).is_some() {
            let arg = self.scalar_input(arg, site);
            return self.expect_named(arg, NameSource::Named(ty), site);
        }
        if let Some(link) = self.link
            && let Some(owner) = link.structure_annotation(ty)
        {
            let target = AnnotationTarget::Structure(owner);
            if self.depth != 0
                && simple
                && bare
                && self.casts.is_empty()
                && self.annotations.active
                && plain_identifier(ty).is_some()
            {
                self.annotations.remember(ty, target);
            }
            return self.expect_target(arg, target, ty, site);
        }
        // Scalars and nominal records need no layout or tag dispatch.
        // A bare name can still denote a transparent record alias.
        if bare && simple {
            return self.expect_named(arg, NameSource::Bare(ty), site);
        }
        if self.standard_str_annotation(ty) {
            let arg = self.scalar_input(arg, site);
            return self.expect_named(arg, NameSource::StandardStr(ty), site);
        }
        if !bare
            && green
                .children()
                .filter_map(|c| c.into_node())
                .all(|n| n.kind() == K::TypePathTail.into())
        {
            let mut parts = ty.children();
            let (module, leaf) = linked::member(identifier(ty)?, parts.next().unwrap(), parts)?;
            let key = format!("{module}::{}", identifier(&leaf)?);
            self.load_library(&module)?;
            if let Some(owner) = self.types_at(ty).owner(&key)
                && self.types.layout(owner).0 == 0
            {
                return if self.all_tags(&arg, |tag| matches!(tag, Tag::Enum(k) if k.owner == owner))
                {
                    Ok(arg)
                } else {
                    Err(mismatch(site))
                };
            }
            // The public type is usable even if its representation and
            // constructor are private to the defining module.
            if self.bundled.has_structure(&key) {
                return if arg.nominal() == Some(&key) {
                    Ok(arg)
                } else {
                    Err(mismatch(site))
                };
            }
        }
        if let Some((_, _, base)) = self.reference_annotation(ty) {
            return self.expect_reference(arg, ty, base, site);
        }
        if matches!(arg, Data::Record(Some(_), _) | Data::Variant(..))
            && let Some(id) = self.tree_record_id(&arg)
        {
            return self.check_record_parameters(id, arg, ty, site);
        }
        if let Some(closed) = self.closed_structure_annotation(ty) {
            if !header
                && closed
                    .args
                    .iter()
                    .any(|a| matches!(a, attached::StructureArgument::Open(Some(_))))
            {
                return Err(unsupported(ty));
            }
            return self.closed_structure(arg, closed, site);
        }
        if matches!(arg, Data::Record(Some(_), _))
            && let Some((term, _)) = self.applied_record_term(ty)
        {
            self.check_term(&arg, ty, site, &mut HashMap::new(), &term)?;
            return Ok(arg);
        }
        if let Some(attached::OpenStructure { name, .. }) = self.open_structure(ty) {
            return if arg.nominal() == Some(&name) {
                Ok(arg)
            } else {
                Err(mismatch(site))
            };
        }
        if matches!(arg, Data::Variant(..) | Data::Symbol(..)) {
            return self.check_tag_type(arg, ty, site, false);
        }
        if let Some(group) = self
            .types_at(ty)
            .aliases
            .record(ty, false)
            .or_else(|| one(ty, K::NamedRecordType).ok())
        {
            return self.annotated_record(arg, &group, site, header);
        }
        if let Data::Dense(value) = arg {
            if let Ok(group) = one(ty, K::ParenthesizedTypeGroup) {
                return self.expect_group(Data::Dense(value), &group, site, header);
            }
            return self.expect_dense(value, ty, site);
        }
        let arg = if matches!(arg, Data::Pending(_)) && self.is_list_annotation(ty) {
            self.list_input(arg)
        } else {
            self.scalar_input(arg, site)
        };
        self.arrays.annotation(&arg, ty, site, false);
        if self.is_list_annotation(ty)
            && let apply = self.annotation_list_argument(ty)?
            && let Ok(item) = one(&apply, K::TypeExpression)
        {
            if !arg.is_sequence() {
                return Err(mismatch(site));
            }
            // Branches can select different stored sequences. Open
            // each run before checking its declared constructor owner.
            if let Data::Segments(parts) = &arg
                && self.contains_stored_argument(&item)
            {
                return self.expect_segments(parts.clone(), ty, site, header);
            }
            if let Ok(center) = lists::ungroup_element(item.clone()) {
                // The two center flows check invariance. A hole keeps the
                // inferred representation, including a scalar register.
                if self.denotes_top(&center) || open_argument(&center) == Some(None) {
                    return Ok(arg);
                }
                if let Some(tags) = symbols::annotation(&center) {
                    return self.demand_symbol_list(arg, &tags, site, None);
                }
                // A checked application uses the same tag table as a closed
                // declaration. Do not open or convert a stored payload.
                if let Some(owner) = self
                    .closed_enum_annotation(&center)
                    .or_else(|| self.decisions.enum_lists.get(ty).copied())
                {
                    return self.demand_enum_list(arg, owner, site);
                }
            }
            if let Some((owner, entry)) = self.entry_type(&item) {
                return self.demand_children(arg, owner, Some(entry), site);
            }
            if let Ok(inner) = lists::ungroup_element(item.clone())
                && let Ok(name) = identifier(&inner)
                && let Some(layout) = self
                    .attached
                    .layouts
                    .get(self.annotated_layout(&inner, &name))
                && layout.recursive
            {
                return self.demand_family_list(arg, TreeFamily::Struct(layout.id), site);
            }
            // An any field can occupy a different number of registers
            // in each element. Check the other fields on each stored row.
            if let Data::List(xs) = &arg
                && xs.owner().is_none()
                && let Some(top) = xs
                    .top
                    .clone()
                    .or_else(|| self.annotated_item_position(&item))
                && top != rows::AnyPosition::Item
            {
                let values = xs
                    .iter()
                    .map(|v| self.expect_in(v.clone(), &item, site, header))
                    .collect::<Check<_>>()?;
                let mut checked = xs.rebuild(values);
                checked.top = Some(top);
                return Ok(Data::List(checked));
            }
            if let Data::Segments(parts) = &arg
                && parts
                    .first()
                    .is_some_and(|p| p.top != Some(rows::AnyPosition::Item))
            {
                return self.expect_segments(parts.clone(), ty, site, header);
            }
            if let Some(depth) = self.stored_item_depth(&item) {
                return self.demand_stored_rows(arg, &item, depth, site, header);
            }
            // Products and nested lists can contain values with
            // constructor tables. Check the original stored rows.
            if let Data::List(xs) = &arg
                && xs.owner().is_none()
                && (self.contains_stored_argument(&item) || xs.iter().any(Data::callable_row))
            {
                let values = xs
                    .iter()
                    .map(|x| self.expect_in(x.clone(), &item, site, header))
                    .collect::<Check<_>>()?;
                let mut values = xs.rebuild(values);
                values.top = self.stored_item_position(&item);
                return Ok(Data::List(values));
            }
            // An empty result has no element to supply its product layout.
            // Consult the annotation even for a bare name such as `point`
            // in `list point`. Scalar annotations still use one register.
            let empty = matches!(arg, Data::Sequence(i) if self.unpinned_empty(i));
            if matches!(arg, Data::Columns(_))
                || (empty || item.first_child().is_some())
                    && self.annotation_scalar_element(ty).is_err()
            {
                return self.demand_columns(arg, &item, site, header);
            }
            // A heterogeneous literal cannot satisfy a fixed scalar
            // element type, even when it came from a function.
            if matches!(arg, Data::List(_) | Data::Segments(_))
                && self.annotation_scalar_element(ty).is_ok()
            {
                return Err(mismatch(site));
            }
        }
        if let Data::Sequence(i) = arg {
            return self.demand_list(i, ty, site);
        }
        if let Ok(group) = one(ty, K::ParenthesizedTypeGroup) {
            return self.expect_group(arg, &group, site, header);
        }
        if ty.children().next().is_some() {
            // A nominal field can take a closed sequence argument. If its
            // element still refers to a parameter of the enclosing struct,
            // point at that occurrence without treating the head as a list.
            if let Some(shape) = owner {
                for argument in kinds::direct_value_arguments(self, ty) {
                    if let Some((_, Some(key), leaf)) = self.open_collection_with_site(&argument)
                        && shape.slot(&key).is_some()
                    {
                        return Err(unsupported(&leaf));
                    }
                }
            }
            return Err(unsupported(ty));
        }
        self.expect_named(arg, NameSource::Named(ty), site)
    }

    fn expect_reference(
        &mut self,
        arg: Data,
        ty: &Node,
        base: references::Center,
        site: &Node,
    ) -> Check<Data> {
        // A nominal tag alone gives no evidence about the private run.
        if arg.reference_run().is_some() && !self.decisions.reference_checks.contains(ty) {
            return Err(unsupported(site));
        }
        arg.check_reference_center(self, base, site, ty)
    }

    pub(super) fn expect_group(
        &mut self,
        arg: Data,
        group: &Node,
        site: &Node,
        header: bool,
    ) -> Check<Data> {
        if !comma(group) && group.children().count() == 1 {
            return self.expect_in(arg, &single(group)?, site, header);
        }
        let Data::Tuple(xs) = arg else {
            return Err(mismatch(site));
        };
        if xs.len() != group.children().count() {
            return Err(error(site, Cause::Arity));
        }
        let xs = xs
            .iter()
            .zip(group.children())
            .map(|(x, t)| self.expect_in(x.clone(), &t, site, header))
            .collect::<Check<Vec<_>>>()?;
        Ok(Data::Tuple(xs.into()))
    }

    fn mixed_fields(
        &mut self,
        arg: Data,
        term: &kinds::Term,
        ty: &Node,
        site: &Node,
    ) -> Check<Data> {
        use kinds::{Constructor as C, Head as H};
        let H::Known(C::Structure(owner)) = term.head else {
            return Err(unsupported(ty));
        };
        let Data::Record(Some(name), mut fields) = arg else {
            return Err(mismatch(site));
        };
        let layout = self
            .attached
            .layouts
            .get(&name)
            .filter(|l| l.id == owner)
            .ok_or_else(|| mismatch(site))?
            .clone();
        let columns = layout.fields.as_deref().ok_or_else(|| unsupported(ty))?;
        if let Some(cps) = &mut self.cps {
            cps.mixed_numbers(ty, columns, &term.args);
        }
        for (field, column) in columns {
            let attached::Column::Parameter(i) = column else {
                continue;
            };
            let fixed = &term.args[*i];
            let H::Known(target) = fixed.head else {
                continue;
            };
            let v = fields.get(field).ok_or_else(|| mismatch(site))?;
            if matches!(v, Data::Never(_)) {
                continue;
            }
            match target {
                C::Scalar(_) | C::Structure(_) if fixed.args.is_empty() => {
                    let target = target.name(self);
                    if v.nominal() != Some(&target) {
                        let converted = self.convert_named(v.clone(), &target, true, site)?;
                        Rc::make_mut(&mut fields).insert(field.clone(), converted);
                    }
                }
                _ => self.check_term(v, ty, site, &mut HashMap::new(), fixed)?,
            }
        }
        Ok(Data::Record(Some(name), fields))
    }

    // Only represented arguments need a runtime conversion. Column
    // indices can repeat and need not follow the order of the fields.
    fn closed_structure(
        &mut self,
        arg: Data,
        closed: attached::ClosedStructure,
        site: &Node,
    ) -> Check<Data> {
        let Data::Record(Some(name), mut fields) = arg else {
            return Err(mismatch(site));
        };
        if name != closed.name {
            return Err(mismatch(site));
        }
        for (field, slot) in closed
            .layout
            .fields
            .as_ref()
            .ok_or_else(|| unsupported(site))?
        {
            let attached::Column::Parameter(i) = slot else {
                continue;
            };
            let v = fields.get(field).ok_or_else(|| mismatch(site))?;
            if matches!(v, Data::Never(_)) {
                continue;
            }
            let argument = &closed.args[*i];
            if let attached::StructureArgument::Sequence(ty) = argument {
                let mut checked = self.expect_in(v.clone(), ty, site, false)?;
                if identifier(ty).as_deref() != Ok("array")
                    && matches!(checked, Data::Sequence(_) | Data::Columns(_))
                {
                    // Like a structural record's ListView column, the
                    // declared list view has its own register. The
                    // original source array keeps its array capability.
                    checked = self.snapshot(&checked, site)?;
                    self.arrays.retain_list_view(&checked);
                }
                Rc::make_mut(&mut fields).insert(field.clone(), checked);
                continue;
            }
            let attached::StructureArgument::Fixed(ty, bound) = argument else {
                // The signature graph relates open columns across the whole header.
                // No runtime conversion was requested for this represented field.
                continue;
            };
            match bound {
                attached::Upper::Nominal(id) => {
                    let (owner, _) = self
                        .attached
                        .layout_by_id(*id)
                        .ok_or_else(|| unsupported(site))?;
                    if v.nominal() != Some(owner.as_ref()) {
                        let owner = owner.to_string();
                        let converted = self.convert_named(v.clone(), &owner, true, site)?;
                        Rc::make_mut(&mut fields).insert(field.clone(), converted);
                    }
                }
                attached::Upper::Scalar(base) => {
                    if !matches!(v,Data::Scalar(b,_) if b==base) {
                        let converted =
                            self.expect_named(v.clone(), NameSource::Named(ty), site)?;
                        Rc::make_mut(&mut fields).insert(field.clone(), converted);
                    }
                }
            }
        }
        Ok(Data::Record(Some(name), fields))
    }

    // An open return annotation whose row has already passed T3.
    pub(super) fn checked_result(
        &mut self,
        arg: Data,
        ty: &Node,
        site: &Node,
        header: bool,
    ) -> Check<Data> {
        if self.decisions.binding_arrows.contains(ty) {
            return self.bind_checked_arrow(arg, ty, site);
        }
        if matches!(arg, Data::Never(_))
            || identifier_text(ty).as_deref() == Ok("_")
            || self.types_at(ty).top_annotation(ty)
        {
            return Ok(arg);
        }
        if let Data::Choice(i) = arg {
            return self.each_member(i, site, |d, v| d.checked_result(v, ty, site, header));
        }
        if let Some(inner) = transparent_type_group(ty, true) {
            return self.expect_in(arg, &inner, site, header);
        }
        if let Some(declared) = self.types_at(ty).aliases.plain_at(ty) {
            return self.expect_in(arg, &declared, site, header);
        }
        if self.types_at(ty).aliases.linked_scalar_at(ty).is_some() {
            let arg = self.scalar_input(arg, site);
            return self.expect_named(arg, NameSource::Named(ty), site);
        }
        if let Some(record) =
            named_record_after_row(ty).or_else(|| self.types_at(ty).aliases.record(ty, true))
        {
            return self.annotated_record(arg, &record, site, header);
        }
        if header && let Some(matrix) = self.open_dense_result(ty) {
            return dense::checked_operand(arg, matrix, site);
        }
        if let Some((_, base)) = self.reference_result_annotation(ty) {
            return self.expect_reference(arg, ty, base, site);
        }
        if let Some(term) = self.mixed_annotation(ty, header) {
            return self.mixed_fields(arg, &term, ty, site);
        }
        if let Some(closed) = self.closed_structure_annotation(ty) {
            if !header
                && closed
                    .args
                    .iter()
                    .any(|a| matches!(a, attached::StructureArgument::Open(Some(_))))
            {
                return Err(unsupported(ty));
            }
            return self.closed_structure(arg, closed, site);
        }
        if matches!(arg, Data::Symbol(..) | Data::Variant(..)) {
            return self.check_tag_type(arg, ty, site, false);
        }
        if self.is_list_annotation(ty) || self.standard_str_annotation(ty) {
            return self.expect(arg, ty, site);
        }
        if let Some(group) = ty.children().nth(1) {
            if group.kind() == K::ParenthesizedTypeGroup {
                return self.expect_group(arg, &group, site, header);
            }
            return if matches!(&arg, Data::Tuple(xs) if xs.is_empty()) {
                Ok(arg)
            } else {
                Err(mismatch(site))
            };
        }
        let arg = self.scalar_input(arg, site);
        self.expect_named(arg, NameSource::Named(ty), site)
    }

    // §6.5. An expected type sees the members of a union one by one.
    // A CPS site needs a single static path. This choice is dynamic.
    pub(super) fn each_member(
        &mut self,
        choice: usize,
        site: &Node,
        apply: impl FnMut(&mut Self, Data) -> Check<Data>,
    ) -> Check<Data> {
        let value = self.dispatch(choice, site, apply)?;
        if let Some(facts) = &mut self.cps {
            facts.cast(site, None);
        }
        Ok(value)
    }

    fn expect_named(&mut self, arg: Data, source: NameSource<'_>, site: &Node) -> Check<Data> {
        if let Data::Choice(i) = arg {
            return self.each_member(i, site, |d, v| d.expect_named(v, source, site));
        }
        // Keep canonical and bundled names borrowed until a user-defined
        // cast actually needs to reenter the driver.
        let owned;
        let to = match source {
            NameSource::StandardStr(_) => "str",
            NameSource::Bare(ty) | NameSource::Named(ty) => {
                let aliases = &self.types_at(ty).aliases;
                if matches!(source, NameSource::Bare(_))
                    && let Some(group) = aliases.record(ty, false)
                {
                    return self.annotated_record(arg, &group, site, false);
                }
                let name = if let Some(name) = plain_identifier(ty) {
                    name
                } else {
                    owned = identifier(ty)?;
                    &owned
                };
                self.annotated_layout(ty, aliases.canonical_at(ty, name))
            }
        };
        // A plain identifier cannot be a parameter binder. Record it
        // only after alias, module and nominal resolution have succeeded.
        if let NameSource::Bare(ty) = source
            && self.casts.is_empty()
            && let Some(base) = Base::from_name(to)
            && base.name() == to
            && plain_identifier(ty) == Some(to)
        {
            let target = AnnotationTarget::Scalar(base);
            if self.depth != 0 && self.annotations.active {
                self.annotations.remember(ty, target);
            }
            return self.expect_target(arg, target, ty, site);
        }
        let (NameSource::StandardStr(ty) | NameSource::Bare(ty) | NameSource::Named(ty)) = source;
        if arg.nominal() == Some(to) {
            self.unconverted(site, annotation_component(ty));
            return Ok(arg);
        }
        let to = to.to_owned();
        self.convert_named(arg, &to, annotation_component(ty), site)
    }

    fn expect_target(
        &mut self,
        arg: Data,
        target: AnnotationTarget<'_>,
        ty: &Node,
        site: &Node,
    ) -> Check<Data> {
        // A scalar read from a column can still carry a concrete static
        // tag. Materialize it only for a nominal conversion.
        let arg = if matches!(target, AnnotationTarget::Structure(_)) && !self.casts.is_empty() {
            self.cast_operand(arg)
        } else {
            arg
        };
        let from = arg.nominal();
        let to = match target {
            AnnotationTarget::Scalar(base) => base.name(),
            AnnotationTarget::Structure(_) if from.is_none() => return Err(mismatch(site)),
            AnnotationTarget::Structure(name) => name,
        };
        if from == Some(to) {
            if !self.casts.is_empty() {
                self.unconverted(site, annotation_component(ty));
            }
            return Ok(arg);
        }
        self.convert_named(arg, to, annotation_component(ty), site)
    }

    /// §6.5. Enter a named type through a visible sequence of declarations.
    /// A component of a larger expected type shares the site of its
    /// container, which the CPS compiler must know (`component`).
    pub(super) fn convert_named(
        &mut self,
        arg: Data,
        to: &str,
        component: bool,
        site: &Node,
    ) -> Check<Data> {
        self.convert_in(self.boundary(site), arg, to, component, site)
    }

    /// Convert by the rules of the module that wrote the boundary.
    pub(super) fn convert_in(
        &mut self,
        module: casts::Module,
        arg: Data,
        to: &str,
        component: bool,
        site: &Node,
    ) -> Check<Data> {
        if let Data::Choice(i) = arg {
            return self.each_member(i, site, |d, v| d.convert_in(module, v, to, component, site));
        }
        let arg = match self.enter_named(arg, to, site)? {
            Named::Member(value) => {
                self.unconverted(site, component);
                return Ok(value);
            }
            Named::Other(arg) => self.cast_operand(arg),
        };
        let from = self
            .cast_type(&arg, site)
            .ok_or_else(|| arg.incompatible(site, to))?;
        let target = Base::from_name(to)
            .map(kinds::Constructor::Scalar)
            .or_else(|| {
                self.attached
                    .layouts
                    .get(to)
                    .map(|l| kinds::Constructor::Structure(l.id))
            })
            .ok_or_else(|| mismatch(site))?;
        let path = self
            .casts
            .path(module, &from, &kinds::Term::known(target))
            .ok_or_else(|| mismatch(site))?;
        self.run_casts(arg, path, component, site)
    }

    pub(super) fn construct_element(
        &mut self,
        value: Data,
        to: &kinds::Term,
        site: &Node,
    ) -> Check<Data> {
        if let Data::Choice(i) = value {
            return self.each_member(i, site, |d, part| d.construct_element(part, to, site));
        }
        let module = self.boundary(site);
        if let Some(from) = self.cast_type(&value, site)
            && let Some(path) = self.casts.path(module, &from, to)
        {
            return self.run_casts(value, path, false, site);
        }
        self.unconverted(site, false);
        Ok(value)
    }

    fn run_casts(
        &mut self,
        mut value: Data,
        path: Vec<casts::Step>,
        component: bool,
        site: &Node,
    ) -> Check<Data> {
        if let Some(facts) = &mut self.cps {
            facts.cast(site, (!component).then_some(&path));
        }
        for casts::Step { rule, target } in path {
            let mut local = Env::at(rule.position);
            local.insert(rule.param.clone(), value);
            let writer = self.writer.take();
            let result = self.call_body(&mut local, &rule.body);
            self.writer = writer;
            value = result?;
            if let kinds::Head::Known(kinds::Constructor::Scalar(base)) = target.head {
                let Named::Member(actual) = self.enter_named(value, base.name(), site)? else {
                    return Err(mismatch(site));
                };
                value = actual;
            } else if !self
                .cast_type(&value, site)
                .is_some_and(|actual| target.constrain(&actual, &mut HashMap::new()))
            {
                return Err(mismatch(site));
            }
        }
        Ok(value)
    }

    fn unconverted(&mut self, site: &Node, component: bool) {
        // A field checked without a cast says nothing about the conversion of
        // the containing expression, even when both checks share a source node.
        if !component
            && !self.casts.is_empty()
            && let Some(facts) = &mut self.cps
        {
            facts.uncast(site);
        }
    }

    // A member needs no rule. Numeric widening is subtyping, not a cast.
    fn enter_named(&mut self, arg: Data, to: &str, site: &Node) -> Check<Named> {
        if to == "range" && matches!(arg, Data::Range(_)) {
            return Ok(Named::Member(arg));
        }
        if to == "unit" {
            return if matches!(&arg, Data::Tuple(xs) if xs.is_empty()) {
                Ok(Named::Member(arg))
            } else {
                Err(mismatch(site))
            };
        }
        if let Some(t) = Base::from_name(to) {
            match arg {
                Data::Inferred(..) => {
                    return Ok(Named::Member(self.store(t, arg.require(t, site)?)));
                }
                Data::Scalar(b, e) if b.below(t) => {
                    if b == t {
                        return Ok(Named::Member(Data::Scalar(b, e)));
                    }
                    return Ok(Named::Member(
                        self.store(t, Expr::Ascribe(Union::atom(t), Box::new(e))),
                    ));
                }
                _ => {}
            }
        }
        if matches!(&arg,Data::Record(Some(name),_) if name==to) {
            return Ok(Named::Member(arg));
        }
        Ok(Named::Other(arg))
    }
}

#[test]
fn repeated_annotation_uses_the_layout_of_its_source_root() {
    let prelude = Prelude::standard().unwrap();
    let mut driver = prelude.driver().unwrap();
    driver.depth = 1;
    let source = prelude.surface("my x: int = 0".into()).unwrap().root;
    let ty = source
        .descendants()
        .find(|n| n.kind() == K::TypeExpression)
        .unwrap();
    // Two different source roots share the green annotation and its offset.
    let wrap = || {
        Node::new_root(rowan::GreenNode::new(
            K::Root.into(),
            [ty.green().into_owned().into()],
        ))
    };
    let (left, right) = (wrap(), wrap());
    assert_ne!(left, right);
    let a = left.first_child().unwrap();
    let b = right.first_child().unwrap();
    assert_eq!(a, b);
    driver.bundled.private_layout("m::int".into(), right);
    let input = || Data::literal(Driver::filler(Base::Int));
    let original = driver.expect(input(), &b, &b).err().unwrap();
    let result = driver.with_annotations(|d| {
        d.expect(input(), &a, &a)?;
        d.expect(input(), &b, &b)
    });
    let issue = result.err().expect("the module has a private layout");
    assert_eq!(issue.cause, original.cause);
    assert_eq!(issue.range, original.range);
    assert!(!driver.annotations.active);
    assert!(driver.annotations.targets.is_empty());
}

#[test]
fn loading_a_module_ends_reuse_without_disabling_the_initializer() {
    let prelude = Prelude::standard().unwrap();
    let mut driver = prelude.driver().unwrap();
    let src = "struct packet {tag: int, data: list (int, int, int)}";
    let root = prelude.surface(src.into()).unwrap().root;
    let decl = one(&root, K::StructDeclaration).unwrap();
    let ty = decl
        .descendants()
        .find(|n| n.kind() == K::TypeExpression)
        .unwrap();
    driver.declare(&decl).unwrap();
    driver.depth = 1;
    let fill = |d: &mut Driver<'_>| -> Check<()> {
        d.expect(Data::literal(Driver::filler(Base::Int)), &ty, &ty)?;
        d.empty_record_list("packet".into(), &decl)?;
        assert!(d.annotations.target(&ty).is_some());
        assert!(d.annotations.columns.borrow().contains_key("packet"));
        Ok(())
    };
    driver
        .with_annotations(|d| {
            fill(d)?;
            d.load_library("std::text::config")?;
            assert!(d.annotations.targets.is_empty());
            assert!(d.annotations.columns.borrow().is_empty());
            fill(d)
        })
        .unwrap();
    assert!(driver.annotations.targets.is_empty());
    assert!(driver.annotations.columns.borrow().is_empty());
}
