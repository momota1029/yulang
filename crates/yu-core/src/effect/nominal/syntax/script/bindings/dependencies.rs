//! Candidate edges for the scheduling pass. The actual invocation
//! graph is assembled later, from resolved calls. Record each occurrence
//! once so scheduling can resolve its name without scanning the body.
use super::*;
use smol_str::SmolStr;
use std::collections::HashSet;
use yu_syntax::SyntaxToken;

mod projection;
mod site;
mod walk;
pub(in super::super) use projection::Bodies;
use projection::{Capture, Event as ReadEvent, Mode};
pub(in super::super) use site::Reference;

// §§2.1, 4.2. Only a direct lambda on an immutable single name is another
// spelling of the ordinary callable. Never search a computed RHS for one.
fn named_lambda_body(item: &Node, body: &Node) -> Option<Node> {
    let lambda = direct_lambda(&single(body).ok()?)?;
    let header = item.children().find(|n| n.kind() == K::BindingHeader)?;
    let pattern = one(&header, K::Pattern).ok()?;
    if !one(&pattern, K::IdentifierPattern).is_ok_and(|head| {
        plain_identifier(&head).is_some_and(|name| !matches!(name, "_" | "true" | "false"))
    }) && named_value_annotation(&pattern).is_none()
    {
        return None;
    }
    // Root parameters have their own declaration check; don't walk their defaults.
    lambda.last_child()
}

// The local header is the other spelling of a lambda. Inspect the
// written formal or result only, never its default expression or body.
fn local_header_type_names(
    d: &Driver<'_>,
    pattern: Node,
    function: bool,
) -> (smallvec::SmallVec<[Node; 2]>, bool) {
    let mut annotations = smallvec::SmallVec::new();
    if !function {
        let Some(pattern) = parameter_pattern(pattern) else {
            return (annotations, false);
        };
        if let Some(ty) = value_annotation(&pattern, true) {
            annotations.push(ty);
            return (annotations, false);
        }
        // Like a local signature, a newly checked tuple must be in the
        // ordinary body, not within a surrounding parameter pattern.
        return (d.positional_type_names(&pattern), true);
    }
    let mut parts = pattern.children();
    let Some(head) = parts
        .next()
        .filter(|head| head.kind() == K::IdentifierPattern)
    else {
        return (annotations, true);
    };
    if !plain_identifier(&head).is_some_and(|name| !matches!(name, "_" | "true" | "false"))
        || parts.clone().any(|part| {
            !matches!(
                part.kind(),
                K::PatternCallTail | K::PatternMlApplicationTail | K::PatternTypeAnnotation
            )
        })
    {
        return (annotations, true);
    }
    for part in parts {
        if part.kind() == K::PatternTypeAnnotation {
            annotations.extend(one(&part, K::TypeExpression).ok());
        } else {
            annotations.extend(
                part.children()
                    .filter(|node| node.kind() == K::Pattern)
                    .flat_map(|pat| d.written_pattern_type_names(pat)),
            );
        }
    }
    (annotations, true)
}

impl Driver<'_> {
    // §§2.1, 3b.7, 4.2. Resolve written local value and callable signature type names
    // even when the enclosing ordinary function has no demanded specialization.
    // This is name resolution, not a replacement for graph typing.
    pub(in super::super) fn check_local_written_type_names(
        &self,
        item: &Node,
        mut starts: Option<&[rowan::TextSize]>,
    ) -> Check<()> {
        if item.kind() != K::BindingStatement {
            return Ok(());
        }
        let ordinary_owner = |node: &Node| {
            node.children()
                .find(|n| n.kind() == K::BindingHeader)
                .and_then(|header| one(&header, K::Pattern).ok())
                .is_some_and(|pat| !pat.children().any(|n| n.kind() == K::PatternFieldTail))
        };
        let excluded = |kind| {
            matches!(
                kind,
                K::RoleDeclaration
                    | K::ImplDeclaration
                    | K::StructDeclaration
                    | K::ActDeclaration
                    | K::CastDeclaration
                    | K::DeclarationCompanion
                    | K::InlineDocumentExpression
                    | K::BlockDocumentExpression
                    | K::Manuscript
                    | K::RuleItem
            )
        };
        let Some(body) = item.children().find(|n| n.kind() == K::BindingBody) else {
            return Ok(());
        };
        let start = if super::super::super::modules::function(item) {
            if !ordinary_owner(item) {
                return Ok(());
            }
            body.clone()
        } else {
            // A module's ordinary positional binding has no callable
            // body to visit. Check its written leaves, not its initializer.
            if let Some(pattern) = item
                .children()
                .find(|n| n.kind() == K::BindingHeader)
                .and_then(|header| one(&header, K::Pattern).ok())
                .filter(|pattern| {
                    pattern
                        .first_child()
                        .is_some_and(|head| head.kind() == K::ParenthesizedPattern)
                })
                .and_then(parameter_pattern)
            {
                let annotations = self.positional_type_names(&pattern);
                if !annotations.is_empty() {
                    if !item.ancestors().any(|n| excluded(n.kind())) {
                        for ty in annotations {
                            self.check_ordinary_signature_name(&ty)
                                .map_err(|e| self.locate(&ty, e))?;
                        }
                    }
                    return Ok(());
                }
            }
            let Some(expression) = named_lambda_body(item, &body) else {
                return Ok(());
            };
            expression
        };
        if item.ancestors().any(|n| excluded(n.kind())) {
            return Ok(());
        }
        let green = start.green();
        let mut walk = walk::Walk::new(&start, &green);
        while let Some(kind) = walk.next_annotated(&mut starts) {
            match kind {
                k if excluded(k) => walk.skip_subtree(),
                // Bare names cannot contribute written types. Keep the
                // complete reader for grouped binders and function tails.
                K::BindingHeader if walk.pattern_parts().all(|k| k == K::IdentifierPattern) => {
                    walk.skip_subtree();
                }
                K::LambdaExpression if walk.pattern_parts().any(|k| k != K::IdentifierPattern) => {
                    let node = walk.node();
                    // Lambda parameters share the ordinary signature name
                    // resolver. Keep the original pattern and type sites.
                    let mut annotations = lambda::parameters(node)
                        .filter_map(|parameter| {
                            let lambda::Parameter::Pattern(pat) = parameter else {
                                return None;
                            };
                            Some(pat)
                        })
                        .flat_map(|pat| self.written_pattern_type_names(pat))
                        .peekable();
                    // Only examine ancestors when there is an annotation
                    // to resolve. Defaults and nonordinary owners retain
                    // their existing elaboration paths.
                    if annotations.peek().is_some()
                        && node
                            .ancestors()
                            .skip(1)
                            .take_while(|n| n != &body)
                            .all(|n| {
                                !matches!(n.kind(), K::Pattern | K::BindingHeader)
                                    && (n.kind() != K::BindingStatement || ordinary_owner(&n))
                            })
                    {
                        let mut kinds = kinds::WrittenKinds::default();
                        for ty in annotations {
                            self.check_ordinary_signature_name(&ty)
                                .map_err(|e| self.locate(&ty, e))?;
                            kinds.observe(self, &ty);
                        }
                        kinds.check(self)?;
                    }
                }
                K::BindingHeader => {
                    let header = walk.node();
                    if let Some(binding) = header.parent()
                        && binding.kind() == K::BindingStatement
                        && binding.children().any(|n| n.kind() == K::BindingBody)
                        && let Ok(pattern) = one(header, K::Pattern)
                    {
                        let function = super::super::super::modules::function(&binding);
                        let (annotations, ordinary_body_only) =
                            local_header_type_names(self, pattern, function);
                        if !annotations.is_empty()
                            && (!ordinary_body_only
                                || ordinary_owner(&binding)
                                    && binding.ancestors().skip(1).take_while(|n| n != &body).all(
                                        |n| !matches!(n.kind(), K::Pattern | K::BindingHeader),
                                    ))
                            && binding
                                .ancestors()
                                .skip(1)
                                .filter(|n| n.kind() == K::BindingStatement)
                                .all(|n| ordinary_owner(&n))
                        {
                            let mut kinds = kinds::WrittenKinds::default();
                            for ty in annotations {
                                self.check_ordinary_signature_name(&ty)
                                    .map_err(|e| self.locate(&ty, e))?;
                                // A simple local value annotation also owns one
                                // written type, separate from any lambda RHS.
                                // Do not combine the leaves of a positional binding.
                                if function || !ordinary_body_only {
                                    kinds.observe(self, &ty);
                                }
                            }
                            kinds.check(self)?;
                        }
                    }
                    // A default or parameter does not belong to the
                    // function's ordinary value-initializer body.
                    walk.skip_subtree();
                }
                _ => {}
            }
        }
        Ok(())
    }

    // Some unsupported source graphs can be left without a scheme. An
    // ordinary written value arrow must nevertheless have a checked
    // annotation, including when its enclosing declaration is unused.
    pub(in super::super) fn require_binding_arrows(
        &self,
        item: &Node,
        mut starts: Option<&[rowan::TextSize]>,
    ) -> Check<()> {
        let green = item.green();
        let mut walk = walk::Walk::new(item, &green);
        while let Some(kind) = walk.next_annotated(&mut starts) {
            match kind {
                K::InlineDocumentExpression
                | K::BlockDocumentExpression
                | K::Manuscript
                | K::RuleItem => walk.skip_subtree(),
                // named_value_annotation requires a direct type tail.
                K::BindingHeader
                    if !walk.pattern_parts().any(|k| k == K::PatternTypeAnnotation) =>
                {
                    walk.skip_subtree();
                }
                K::BindingHeader => {
                    let header = walk.node();
                    // An act operation or a role method signature has a
                    // BindingHeader too, but no value initializer. Only
                    // declarations with a body can owe a stored-view check.
                    if header.parent().is_some_and(|binding| {
                        binding.kind() == K::BindingStatement
                            && binding.children().any(|part| part.kind() == K::BindingBody)
                    }) && let Ok(pattern) = one(header, K::Pattern)
                    {
                        // An unused function can have a written callable
                        // result even if its enclosing graph was deferred.
                        let annotation = if let Some(ty) = named_value_annotation(&pattern) {
                            self.stored_arrow(&ty).map(|check| (ty, check))
                        } else if pattern.children().any(|p| {
                            matches!(p.kind(), K::PatternCallTail | K::PatternMlApplicationTail)
                        }) && let Some(tail) = pattern
                            .last_child()
                            .filter(|n| n.kind() == K::PatternTypeAnnotation)
                            && let Ok(ty) = one(&tail, K::TypeExpression)
                        {
                            self.returned_arrow(&ty).map(|check| (ty, check))
                        } else {
                            None
                        };
                        if let Some((ty, checked)) = annotation {
                            checked.map_err(|e| self.locate(&ty, e))?;
                            if !self.decisions.binding_arrows.contains(&ty) {
                                return Err(self.locate(&ty, unsupported(&ty)));
                            }
                        }
                    }
                    walk.skip_subtree();
                }
                _ => {}
            }
        }
        Ok(())
    }
}

impl Driver<'_> {
    pub(in super::super) fn declaration_reads<'a>(
        &'a self,
        f: &'a Definition,
    ) -> impl Iterator<Item = (&'a Reference, Option<&'a Data>)> {
        f.references
            .iter()
            .map(move |r| (r, self.read_dependency(f.position, r)))
    }

    pub(in super::super) fn read_dependency(
        &self,
        position: Option<usize>,
        read: &Reference,
    ) -> Option<&Data> {
        if let Some(root) = read.lookup_anchor(position, self.link.is_some()) {
            self.global_at(position, read.text(), root).ok()?
        } else {
            self.dependency_at(position, &read.token())
        }
    }

    // Both the row solver and the shared-code scheduler must use the
    // declaration's scope. A path head alone is not a reference to a
    // similarly named global. Missing targets are still just hints.
    #[cfg(test)]
    pub(in super::super) fn dependency(
        &self,
        f: &Definition,
        token: &SyntaxToken,
    ) -> Option<&Data> {
        self.dependency_at(f.position, token)
    }

    pub(in super::super) fn dependency_at(
        &self,
        position: Option<usize>,
        token: &SyntaxToken,
    ) -> Option<&Data> {
        let name = token.text();
        let site = token.parent()?;
        if let Some(first) = path_tail(&site) {
            let tails = std::iter::successors(first.next_sibling(), Node::next_sibling)
                .take_while(|n| n.kind() == K::PathTail);
            if let Some(at) = self.module_path(position, name, &site) {
                let path = std::iter::once(first).chain(tails).collect::<Vec<_>>();
                return self.linked_value(&at.path(&site, &path).ok()?);
            }
            let (owner, leaf) = linked::member(name.to_owned(), first, tails).ok()?;
            let key = identifier(&leaf).ok()?;
            self.bundled
                .qualified(&owner, &key)
                .or_else(|| self.effects.catalog.companion(&owner, &key, &site))
        } else {
            self.global_at(position, name, &site).ok()?
        }
    }
}

#[derive(Default)]
pub(super) struct Reads {
    #[cfg(test)]
    visited: usize,
    // A positionless linked declaration needs each word's ancestry
    // for resolution. Walk their shared prefixes once while available.
    pub exact_words: bool,
    pub references: Vec<Reference>,
    pub qualified: bool,
    pub recursive: bool,
    pub case_choices: Option<CaseChoices>,
    pub inline_types: Option<Vec<Node>>,
}

#[derive(Default)]
pub(super) struct CaseChoices {
    pub patterns: Vec<Node>,
    seen: HashSet<Node>,
}

impl CaseChoices {
    fn insert(&mut self, pat: Node) {
        if self.seen.insert(pat.clone()) {
            self.patterns.push(pat);
        }
    }
}

impl Reads {
    pub fn scan(
        &mut self,
        link: Option<&Link>,
        body: &Node,
        name: &str,
        bound: &dyn Fn(&str) -> bool,
    ) {
        self.walk(link, body, name, bound, None);
    }

    fn walk(
        &mut self,
        link: Option<&Link>,
        body: &Node,
        name: &str,
        bound: &dyn Fn(&str) -> bool,
        bodies: Option<&Bodies>,
    ) {
        let mut capture = Capture::default();
        Scope {
            capture: &mut capture,
            inherited: None,
            reads: self,
            link,
            name,
            bound,
            until: HashMap::new(),
            pending: Vec::new(),
            records: Vec::new(),
        }
        .visit(body, bodies.is_some());
        if let Some(bodies) = bodies {
            capture.finish(bodies, self);
        }
    }
}

fn excludes_inline(kind: K) -> bool {
    matches!(
        kind,
        K::BindingHeader
            | K::Pattern
            | K::RoleDeclaration
            | K::ImplDeclaration
            | K::ActDeclaration
            | K::StructDeclaration
            | K::CastDeclaration
            | K::DeclarationCompanion
            | K::InlineDocumentExpression
            | K::BlockDocumentExpression
            | K::Manuscript
            | K::RuleItem
    )
}

impl Scope<'_> {
    fn visit(&mut self, body: &Node, nested: bool) {
        let scope = self;
        let link = scope.link;
        let green = body.green();
        let defer = !scope.reads.exact_words && matches!(green, std::borrow::Cow::Borrowed(_));
        let mut walk = walk::Walk::new(body, &green);
        // A default is visited separately under a pattern. Preserve
        // ancestors outside the starting node, once per walk.
        let outer = std::cell::LazyCell::new(|| {
            body.ancestors().skip(1).any(|n| excludes_inline(n.kind()))
        });
        let inline = scope.reads.inline_types.is_some();
        let mut barrier = usize::MAX;
        let mut next_function = false;
        let infixes = std::cell::LazyCell::new(|| link.and_then(|l| l.file_infixes(body)));
        while let Some(kind) = walk.next() {
            #[cfg(test)]
            {
                scope.reads.visited += 1;
            }
            if nested && scope.capture.depth() != 0 {
                scope.capture.leave(walk.depth());
            }
            if inline && walk.depth() <= barrier {
                barrier = if excludes_inline(kind) {
                    walk.depth()
                } else {
                    usize::MAX
                };
            }
            match kind {
                K::OperatorChain => {
                    // Most chains end in an ordinary operand. Inspect the
                    // immutable kind before allocating a cursor for the tail.
                    if walk
                        .green()
                        .children()
                        .rev()
                        .find_map(rowan::NodeOrToken::into_node)
                        .is_some_and(|t| t.kind() == K::WithBodyTail.into())
                        && let Some(tail) = walk.node().last_child()
                    {
                        scope.with_names(&tail);
                    }
                }
                K::BindingHeader => {
                    if let Some(local) = walk.plain_local() {
                        // Advancing straight to the pattern also opens
                        // all preceding declarations ready at its header.
                        scope.advance(local.pattern);
                        scope.pending.push((
                            local.ready,
                            local.end,
                            PendingNames::One(SmolStr::new(local.name)),
                            scope.capture.depth(),
                        ));
                        // Arguments are local to this declaration. Install
                        // them at the enclosing depth before opening its RHS
                        // so a replay can still apply its own bound names.
                        next_function = local.parameters.is_some()
                            && nested
                            && walk.next_kind() == Some(K::BindingBody);
                        if let Some(params) = local.parameters {
                            for param in params {
                                scope.hide(SmolStr::new(param), local.ready);
                            }
                        }
                        walk.skip_subtree();
                        continue;
                    }
                    // The pattern visitor scans each default in its own
                    // environment, before introducing its bindings.
                    next_function = nested
                        && walk.next_kind() == Some(K::BindingBody)
                        && super::super::super::modules::function_header(walk.green());
                    if let Some(binding) = walk.node().parent() {
                        scope.binding(&binding);
                    }
                    walk.skip_subtree();
                }
                K::BindingBody if next_function => {
                    next_function = false;
                    if let Ok(rhs) = single(walk.node()) {
                        scope.capture.enter(walk.depth(), rhs);
                    }
                }
                K::LambdaExpression => {
                    let depth = walk.depth();
                    let lambda = walk.node();
                    if nested && depth > 1 {
                        scope.capture.enter(depth, lambda.clone());
                    }
                    scope.lambda(lambda);
                }
                K::Pattern if walk.parent_kind() == Some(K::LambdaExpression) => {
                    walk.skip_subtree();
                }
                K::CaseArm | K::CatchArm => scope.arm(walk.node()),
                K::TypeAnnotationTail
                    if inline
                        && barrier == usize::MAX
                        && !*outer
                        && walk.parent_kind() == Some(K::OperatorChain) =>
                {
                    if let Ok(ty) = one(walk.node(), K::TypeExpression) {
                        scope.capture.annotation(&ty);
                        scope.reads.inline_types.as_mut().unwrap().push(ty);
                    }
                }
                K::PatternAlternationTail | K::PatternAliasTail | K::SymbolPattern => {
                    if let Some(choices) = &mut scope.reads.case_choices {
                        let tail = walk.node();
                        if let Some(pat) = super::super::patterns::choice_pattern_of(tail)
                            .or_else(|| super::super::patterns::nominal_payload_choice_of(tail))
                        {
                            scope.capture.choice(&pat);
                            choices.insert(pat);
                        }
                    }
                }
                K::BracedStatementBlockExpression => scope.braces(walk.node()),
                K::RuleItem
                    if walk
                        .node()
                        .first_child()
                        .is_none_or(|part| part.kind() != K::RuleCapture) =>
                {
                    let token = tokens(walk.node()).next();
                    if let Some(t) = token
                        && t.kind() == K::Identifier
                    {
                        let tag = Mode::Rule(walk.next_kind() == Some(K::PathTail));
                        let pc = t.text_range().start().into();
                        if let Some(min) = scope.candidate(t.text(), pc) {
                            scope.emit(Reference::Exact(t), tag, min);
                        }
                    }
                }
                // §2.4. A local binding can shadow a nullfix operator
                // from the prelude. Retain that capture for nested bodies.
                K::IdentifierExpression
                | K::NullfixOperatorUse
                | K::PrefixOperatorUse
                | K::InfixOperatorUse => {
                    // Infix declarations belong to the file root shared by
                    // this body and all its uses. Only a declared operator
                    // needs the actual occurrence for lexical lookup.
                    if kind == K::InfixOperatorUse
                        && !infixes.is_some_and(|ops| {
                            walk.word().is_some_and(|(t, _)| ops.contains_key(t.text()))
                        })
                    {
                        continue;
                    }
                    let tail = walk.next_kind();
                    if tail == Some(K::PathTail) {
                        // Qualified paths have their own namespace.
                        if let Some(t) = tokens(walk.node()).next() {
                            scope.emit(Reference::Exact(t), Mode::Path, 0);
                        }
                    } else if let Some((token, start)) = walk.word()
                        && let Some(min) = scope.candidate(token.text(), start.into())
                        && !((tail == Some(K::AssignmentTail)
                            || tail == Some(K::ColonApplicationTail) && !scope.records.is_empty())
                            && walk.node().next_sibling().is_some_and(|n| scope.label(&n)))
                    {
                        let read = if defer && !token.text().is_empty() {
                            Reference::Word {
                                root: body.clone(),
                                token: token.to_owned(),
                                start,
                                #[cfg(any(test, not(target_family = "wasm")))]
                                head: walk.start(),
                            }
                        } else {
                            Reference::Exact(tokens(walk.node()).next().unwrap())
                        };
                        scope.emit(read, Mode::Word, min);
                    }
                }
                _ => (),
            }
        }
    }
}

struct Scope<'a> {
    reads: &'a mut Reads,
    link: Option<&'a Link>,
    name: &'a str,
    bound: &'a dyn Fn(&str) -> bool,
    capture: &'a mut Capture,
    inherited: Option<&'a mut dyn FnMut(&str) -> usize>,
    until: HashMap<SmolStr, Visibility>,
    pending: Vec<(u32, u32, PendingNames, usize)>,
    records: Vec<u32>,
}

enum PendingNames {
    One(SmolStr),
    Group(HashSet<String>),
}

impl Scope<'_> {
    // Recognize each record once. A bare {x: f} can be a colon
    // application, even inside a different record's right hand side.
    fn braces(&mut self, block: &Node) {
        self.advance(block.text_range().start().into());
        if product::record_literal(block) || self.argument_record(block) {
            self.records.push(block.text_range().end().into());
        }
    }

    fn argument_record(&self, block: &Node) -> bool {
        let Some(arg) = block.parent().filter(|n| n.kind() == K::OperatorChain) else {
            return false;
        };
        let Some(owner) = arg.parent() else {
            return false;
        };
        let argument = match owner.kind() {
            K::CallTail | K::MlArgument => true,
            K::ColonApplicationTail => !self.label(&owner),
            K::AssignmentTail => self.label(&owner),
            _ => false,
        };
        argument && product::argument_record(&arg).is_some()
    }

    fn label(&self, tail: &Node) -> bool {
        match tail.kind() {
            K::AssignmentTail => tail.parent().is_some_and(|arg| {
                arg.parent().is_some_and(|p| p.kind() == K::CallTail)
                    && apply::named_parts(&arg).is_some()
            }),
            K::ColonApplicationTail => {
                let Some(&end) = self.records.last() else {
                    return false;
                };
                tail.parent()
                    .and_then(|chain| chain.parent())
                    .filter(|stmt| stmt.kind() == K::Statement)
                    .and_then(|stmt| stmt.parent())
                    .is_some_and(|block| {
                        block.kind() == K::BracedStatementBlockExpression
                            && u32::from(block.text_range().end()) == end
                    })
            }
            _ => false,
        }
    }

    fn with_names(&mut self, tail: &Node) {
        let Ok(entries) = with_scope::entries(tail) else {
            return;
        };
        let end = tail.text_range().end().into();
        let mut private = HashSet::new();
        for (_, key, exported) in entries.flatten() {
            if key == "_" {
                continue;
            }
            if exported {
                self.hide(key, end);
            } else {
                private.insert(key);
            }
        }
        if !private.is_empty() {
            self.pending.push((
                tail.text_range().start().into(),
                end,
                PendingNames::Group(private),
                self.capture.depth(),
            ));
        }
    }

    fn hide(&mut self, name: impl Into<SmolStr>, end: u32) {
        self.until
            .entry(name.into())
            .or_default()
            .add(self.capture.depth(), end);
    }

    // A value does not bind its own RHS. Ranges of declarations in
    // preorder are nested or disjoint, so each pending declaration
    // enters scope exactly once on reaching the next sibling.
    fn binding(&mut self, n: &Node) {
        self.advance(n.text_range().start().into());
        let Some(block) = n
            .parent()
            .and_then(|s| s.parent())
            .and_then(|b| {
                if b.kind() == K::YmMy {
                    return b
                        .ancestors()
                        .find(|a| matches!(a.kind(), K::BlockDocumentExpression | K::Manuscript));
                }
                Some(b)
            })
            .filter(|b| {
                matches!(
                    b.kind(),
                    K::BracedStatementBlockExpression
                        | K::IndentedStatementBlock
                        | K::BlockDocumentExpression
                        | K::Manuscript
                )
            })
        else {
            return;
        };
        let Some(pat) = n.first_child().and_then(|h| h.first_child()) else {
            return;
        };
        if let Ok(names) = self.names(&pat) {
            self.pending.push((
                n.text_range().end().into(),
                block.text_range().end().into(),
                PendingNames::Group(names),
                self.capture.depth(),
            ));
        }
        for part in pat
            .children()
            .filter(|p| matches!(p.kind(), K::PatternCallTail | K::PatternMlApplicationTail))
        {
            for arg in part.children() {
                self.pattern(&arg, n);
            }
        }
    }

    // The guard and body share these bindings. A pattern may itself
    // refer to the outer scope, so delay hiding until after all patterns.
    fn arm(&mut self, arm: &Node) {
        self.advance(arm.text_range().start().into());
        let mut bound = HashSet::new();
        let mut start = None;
        for pat in arm.children().take_while(|n| n.kind() == K::Pattern) {
            start = Some(pat.text_range().end().into());
            // Leave malformed patterns to the pattern checker.
            if binders::arm_names(&pat, &mut bound).is_err() {
                return;
            }
        }
        if let Some(pc) = start
            && !bound.is_empty()
        {
            self.pending.push((
                pc,
                arm.text_range().end().into(),
                PendingNames::Group(bound),
                self.capture.depth(),
            ));
        }
    }

    fn names(&mut self, pat: &Node) -> Check<HashSet<String>> {
        let pc = pat.text_range().start().into();
        self.advance(pc);
        binders::with_defaults(pat, |rhs, earlier| {
            if self.capture.depth() == 0 {
                self.reads.scan(self.link, rhs, self.name, &|key| {
                    earlier.contains(key)
                        || self.until.get(key).is_some_and(|span| pc < span.end)
                        || (self.bound)(key)
                });
                return;
            }
            // A default has its own local environment. It contributes to
            // every open body, but does not itself open a replayable cut.
            // Earlier fields and local binders hide from every such body.
            let mut inherited = |word: &str| {
                if earlier.contains(word) {
                    return usize::MAX;
                }
                let outer = self.inherited.as_mut().map_or(0, |f| f(word));
                let here = self
                    .until
                    .get_mut(word)
                    .filter(|s| pc < s.end)
                    .map_or(0, |s| s.threshold(pc));
                here.max(outer)
            };
            Scope {
                reads: self.reads,
                link: self.link,
                name: self.name,
                bound: self.bound,
                capture: self.capture,
                inherited: Some(&mut inherited),
                until: HashMap::new(),
                pending: Vec::new(),
                records: Vec::new(),
            }
            .visit(rhs, false);
        })
    }

    fn pattern(&mut self, pat: &Node, body: &Node) {
        if let Ok(names) = self.names(pat) {
            for key in names {
                self.hide(key, body.text_range().end().into());
            }
        }
    }

    fn lambda(&mut self, n: &Node) {
        for param in lambda::parameters(n) {
            match param {
                lambda::Parameter::Name(t) if t.text() != "_" => {
                    self.hide(t.text(), n.text_range().end().into());
                }
                lambda::Parameter::Name(_) => (),
                lambda::Parameter::Pattern(pat) => self.pattern(&pat, n),
            }
        }
    }

    fn advance(&mut self, pc: u32) {
        while self.records.last().is_some_and(|&end| end <= pc) {
            self.records.pop();
        }
        while self.pending.last().is_some_and(|(start, ..)| *start <= pc) {
            let (_, end, names, depth) = self.pending.pop().unwrap();
            match names {
                PendingNames::One(key) => self.until.entry(key).or_default().add(depth, end),
                PendingNames::Group(keys) => {
                    for key in keys {
                        self.until.entry(key.into()).or_default().add(depth, end);
                    }
                }
            }
        }
    }

    // If even the innermost open declaration hides this occurrence,
    // no containing declaration can require its Rowan token.
    fn candidate(&mut self, name: &str, pc: u32) -> Option<usize> {
        let depth = self.capture.depth();
        if depth == 0 && (self.bound)(name) {
            return None;
        }
        self.advance(pc);
        let mut min = self.inherited.as_mut().map_or(0, |f| f(name));
        if let Some(span) = self.until.get_mut(name).filter(|span| pc < span.end) {
            if depth == 0 {
                return None;
            }
            min = min.max(span.threshold(pc));
        }
        (min <= depth).then_some(min)
    }

    fn emit(&mut self, t: Reference, mode: Mode, min: usize) {
        if self.capture.depth() != 0 {
            self.capture.record(min, ReadEvent(t.clone(), mode));
            if min > 0 || (!matches!(mode, Mode::Path) && (self.bound)(t.text())) {
                return;
            }
        }
        self.reads.token(t, mode, self.name);
    }
}

// end answers the outer walk and default expressions directly. Only
// nested binders need depths. A deferred arm or with entry may become
// active after entering a deeper body, so insertion order is not depth
// order. Each entry in the max heap expires at most once.
#[derive(Default)]
struct Visibility {
    end: u32,
    inner: std::collections::BinaryHeap<(usize, u32)>,
}

impl Visibility {
    fn add(&mut self, depth: usize, end: u32) {
        self.end = self.end.max(end);
        if depth != 0 {
            self.inner.push((depth, end));
        }
    }

    fn threshold(&mut self, pc: u32) -> usize {
        while self.inner.peek().is_some_and(|&(_, end)| end <= pc) {
            self.inner.pop();
        }
        self.inner.peek().map_or(1, |&(depth, _)| depth + 1)
    }
}
