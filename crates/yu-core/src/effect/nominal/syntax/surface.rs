//! §1.2. Project the checked, lossless CST once, before collecting names.
//! Doc declarations are trivia for every semantic consumer. Keep their
//! original bytes, including newlines, so all source offsets remain valid.
use super::{Cause, Diagnostic, K, Node};
use rowan::{Children, GreenNode, GreenNodeData, GreenToken, NodeOrToken};

mod edit;
mod infix;
pub(super) mod lexical;
pub(super) mod reference;
pub(super) use infix::operator_bindings;
mod sparse;
pub(super) use edit::{Change, Update};
pub(super) use sparse::{visit_matching, visit_selected, visit_written_sites};

#[derive(Clone)]
pub(super) struct Surface {
    pub root: Node,
    pub sites: Sites,
    pub handlers: bool,
    pub flow: bool,
    pub args: bool,
    pub float_rows: bool,
    pub hdf5: bool,
    pub read_stream: bool,
    pub time: bool,
    pub files: bool,
    pub net: bool,
    pub config: bool,
    pub testing: bool,
    pub math: bool,
    pub math_type: bool,
}

#[derive(Clone, Default)]
pub(super) struct Sites {
    pub infixes: super::modules::infix::Infixes,
    pub embeds: Vec<rowan::TextSize>,
    pub anchors: Vec<rowan::TextSize>,
    pub control_names: bool,
    pub local_libraries: Vec<&'static str>,
    pub programs: Vec<super::prelude::ScriptModule>,
    // A pattern that may miss, a qualified type name, or any type name
    // in a member of a declaration. All are checked where they are
    // written, even if the body never runs.
    pub needs_site_checks: bool,
    // Sorted starts in the projected file. None requests a full walk.
    pub pattern_type_starts: Option<std::sync::Arc<[rowan::TextSize]>>,
    pub case_blocks: bool,
    pub parser_actions: bool,
}

// Keep simple string patterns independent of the standard handler.
// Groups, function calls and non-string captures may need it even
// without an explicit import (§9.1).
fn parser_action(item: &GreenNodeData, parent: &GreenNodeData) -> bool {
    if item.children().any(|n| n.kind() == K::RuleCapture.into()) {
        return false; // Visit the captured item itself.
    }
    if item.children().any(|n| n.kind() == K::StringLiteral.into()) {
        return parent.kind() == K::RuleCapture.into();
    }
    item.children().any(|part| {
        part.kind() == K::RuleAlternation.into()
            || part.kind() == K::RuleQuantifier.into()
            || part
                .into_token()
                .is_some_and(|tok| tok.kind() == K::Identifier.into() && tok.text() != "word")
    })
}

impl Sites {
    // Positions were collected before projection, in original source bytes.
    pub fn declarations(&self, root: &Node) -> impl Iterator<Item = Node> {
        self.anchors.iter().map(|&start| {
            let name = root
                .token_at_offset(start)
                .right_biased()
                .unwrap()
                .parent()
                .unwrap();
            debug_assert!(matches!(
                name.kind(),
                K::IdentifierExpression | K::StringLiteral
            ));
            name
        })
    }
}

pub(super) fn project(file: &yu_syntax::ParsedFile) -> Result<Surface, Diagnostic> {
    project_root(file.green(), file.source())
}

pub(super) fn project_root(root: &GreenNodeData, source: &str) -> Result<Surface, Diagnostic> {
    project_tree::<false>(root, source).map(|(surface, _)| surface)
}

pub(super) fn project_indexed(
    file: &yu_syntax::ParsedFile,
) -> Result<(Surface, Option<lexical::Index>), Diagnostic> {
    project_tree::<true>(file.green(), file.source())
}

// Keep the per-child index check out of ordinary batch compilation.
fn project_tree<const COLLECT: bool>(
    root: &GreenNodeData,
    source: &str,
) -> Result<(Surface, Option<lexical::Index>), Diagnostic> {
    let mut index = COLLECT.then(lexical::Index::default);
    // Expression-only files can have many lines but very few spellings.
    let hint = root.children().len().div_ceil(2).min(128);
    let mut sites = Sites::default();
    let mut annotations = Vec::new();
    let mut qualified = Vec::new();
    let mut program_heads = Vec::new();
    let mut handlers = false;
    let mut flow = false;
    let mut args = false;
    let mut float_rows = false;
    let mut hdf5 = false;
    let mut read_stream = false;
    let mut time = false;
    let mut files = false;
    let mut net = false;
    let mut config = false;
    let mut testing = false;
    let mut math = false;
    let mut math_type = false;
    let mut stack = vec![Frame::new(root, 0, Scope::default())];
    let mut offset = 0;
    let root = loop {
        let frame = stack.last_mut().unwrap();
        let mut part = frame.rest.next();
        let mut kind = frame.node.kind();
        if COLLECT
            && let Some(words) = &mut index
            && let Some(child) = part
        {
            match lexical::classify(root, frame, child) {
                lexical::Part::Name(word) => {
                    words.add(word, hint);
                    // The single identifier token still needs its actual
                    // parent kind for the library and control flags below.
                    kind = child.kind();
                    part = Some(NodeOrToken::Token(word));
                }
                lexical::Part::Plain(t) => {
                    offset += usize::from(t.text_len());
                    continue;
                }
                lexical::Part::Branch => {}
                lexical::Part::Other => index = None,
            }
        }
        match part {
            Some(NodeOrToken::Node(node)) if documentation(node) => {
                let end = offset + usize::from(node.text_len());
                let token = GreenToken::new(K::BlockComment.into(), &source[offset..end]);
                frame.replace(token.into());
                offset = end;
            }
            Some(NodeOrToken::Node(node)) => {
                if node.kind() == K::PathTail.into() && !frame.run_call {
                    frame.run_call = reference::candidate(frame, node);
                }
                if node.kind() == K::StringEscape.into()
                    && frame.node.kind() == K::StringLiteral.into()
                    && node
                        .children()
                        .any(|part| part.kind() == K::StringEscapeUnicodeStart.into())
                    && super::format::unicode_escape(node).is_none()
                {
                    return Err(Diagnostic::new(
                        frame.start..frame.start + usize::from(frame.node.text_len()),
                        Cause::Unsupported(K::StringLiteral),
                    ));
                }
                if node.kind() == K::Pattern.into() && frame.node.kind() == K::BindingHeader.into()
                {
                    sites.needs_site_checks |= check_binding_head(node, offset)?;
                }
                if node.kind() == K::PolymorphicVariantType.into() {
                    check_tag_names(node, offset)?;
                }
                if node.kind() == K::PatternTypeAnnotation.into() {
                    annotations.push(rowan::TextSize::from(offset as u32));
                }
                if !sites.needs_site_checks
                    && node.kind() == K::PatternTypeAnnotation.into()
                    && frame.node.kind() == K::Pattern.into()
                    && frame
                        .node
                        .children()
                        .find_map(|c| c.into_node())
                        .is_some_and(|head| {
                            head.kind() == K::IntegerPattern.into()
                                || head.kind() == K::RangePattern.into()
                                || head.kind() == K::StringLiteral.into()
                                || head.kind() == K::ParenthesizedPattern.into()
                                || head.kind() == K::RecordPattern.into()
                                // An annotated name may resolve to a
                                // nullary constructor. The surface scan
                                // has no declaration scope, so leave that
                                // distinction to the formal checker.
                                || head.kind() == K::IdentifierPattern.into()
                                    && !super::spellings(head).eq([(K::Identifier, "_")])
                        })
                {
                    sites.needs_site_checks = true;
                }
                if node.kind() == K::UseTree.into() && frame.node.kind() == K::YmInlineRef.into() {
                    sites.embeds.push(rowan::TextSize::from(offset as u32));
                }
                math |= node.kind() == K::InlineMathExpression.into()
                    || node.kind() == K::BlockMathExpression.into();
                handlers |= node.kind() == K::CatchArm.into();
                sites.case_blocks |= node.kind() == K::CaseBlock.into();
                if !sites.parser_actions && node.kind() == K::RuleItem.into() {
                    sites.parser_actions = parser_action(node, frame.node);
                }
                let scope = frame.scope;
                // §9.1. Rule syntax used as a value is valid even in a
                // binding default. Only an actual pattern on the binding
                // path is refutable, including in an unused function.
                if (node.kind() == K::RuleLiteral.into() || node.kind() == K::RuleExpression.into())
                    && frame.node.kind() == K::Pattern.into()
                    && scope.binding_pattern
                {
                    return Err(Diagnostic::new(
                        offset..offset + usize::from(node.text_len()),
                        Cause::RefutableParameter,
                    ));
                }
                if !sites.needs_site_checks
                    && (node.kind() == K::TypePathTail.into()
                        || node.kind() == K::TypeExpression.into() && scope.in_member
                        || scope.binding_pattern && may_miss(node, &stack))
                {
                    sites.needs_site_checks = true;
                }
                stack.push(Frame::new(node, offset, scope));
            }
            Some(NodeOrToken::Token(t)) => {
                if t.kind() == K::StringStart.into()
                    && t.text().len() >= 3
                    && let Err((at, actual, expected)) = super::message::heredoc::Layout::measure(
                        &Node::new_root(frame.node.to_owned()),
                    )
                {
                    return Err(Diagnostic::new(
                        frame.start + at.start..frame.start + at.end,
                        Cause::ShallowStringLine { actual, expected },
                    ));
                }
                // A source literal must round to a finite value even in
                // code whose body is never specialized or evaluated.
                if kind == K::FloatLiteral.into() && t.kind() == K::Float.into() {
                    super::list::float_text(t.text()).map_err(|cause| {
                        Diagnostic::new(offset..offset + usize::from(t.text_len()), cause)
                    })?;
                }
                let equation =
                    kind == K::BlockMathExpression.into() && t.kind() == K::Identifier.into();
                if (equation
                    || kind == K::YmHeading.into() && t.kind() == K::Identifier.into()
                    || kind == K::YmInlineRef.into() && t.kind() == K::YmText.into())
                    && declaration_site(&stack)
                    && yu_syntax::is_yumark_identifier(t.text())
                {
                    sites.anchors.push(rowan::TextSize::from(offset as u32));
                    if equation {
                        // Preserve the name's exact span as a declaration site.
                        stack.last_mut().unwrap().replace(
                            GreenNode::new(K::IdentifierExpression.into(), [t.to_owned().into()])
                                .into(),
                        );
                    }
                }
                offset += usize::from(t.text_len());
                // As for file and time, this only controls loading. Resolution
                // and dispatch use the declarations in the imported module.
                if !testing && matches!(t.text(), "assertion" | "assert" | "assert_eq") {
                    testing = true;
                }
                if t.kind() == K::Identifier.into() {
                    if matches!(
                        t.text(),
                        "map"
                            | "set"
                            | "process"
                            | "http"
                            | "env"
                            | "json"
                            | "regex"
                            | "task"
                            | "host"
                    ) && (kind == K::PathTail.into() || kind == K::TypePathTail.into())
                    {
                        qualified.push(rowan::TextSize::from((offset - t.text().len()) as u32));
                    }
                    if t.text() == "std" && kind == K::IdentifierExpression.into() {
                        program_heads.push(rowan::TextSize::from((offset - t.text().len()) as u32));
                    }
                    if t.text() == "char"
                        && kind == K::TypeExpression.into()
                        && !sites.local_libraries.contains(&"std::text::str")
                    {
                        sites.local_libraries.push("std::text::str");
                    }
                    math_type |= t.text() == "math" && kind == K::TypeExpression.into();
                    config |= t.text() == "config"
                        && (kind == K::PathTail.into() || kind == K::TypePathTail.into());
                    if kind == K::PathTail.into()
                        || kind == K::PatternPathTail.into()
                        || kind == K::TypePathTail.into()
                        || kind == K::IdentifierExpression.into()
                        || kind == K::IdentifierPattern.into()
                        || kind == K::TypeExpression.into()
                    {
                        match t.text() {
                            "net" | "server" | "net_err" => net = true,
                            "file" => files = true,
                            "args" => args = true,
                            "float_rows" => float_rows = true,
                            "hdf5" => hdf5 = true,
                            "read_stream" => read_stream = true,
                            _ => (),
                        }
                    }
                    time |= match t.text() {
                        "time" => {
                            kind == K::PathTail.into()
                                || kind == K::TypePathTail.into()
                                || kind == K::PatternPathTail.into()
                        }
                        "clock" => {
                            kind == K::IdentifierExpression.into()
                                || kind == K::IdentifierPattern.into()
                                || kind == K::TypeExpression.into()
                        }
                        _ => false,
                    };
                }
                if !sites.control_names && t.kind() == K::Identifier.into() {
                    sites.control_names = matches!(t.text(), "loop" | "any" | "all" | "junction");
                }
                if !flow
                    && (t.kind() == K::Identifier.into() || kind == K::NullfixOperatorUse.into())
                {
                    flow = match t.text() {
                        "loop" => t.kind() == K::Identifier.into(),
                        "Fold" => kind == K::TypeExpression.into(),
                        "last" | "next" | "redo" => kind == K::NullfixOperatorUse.into(),
                        _ => false,
                    };
                }
            }
            None => {
                let current = stack.pop().unwrap();
                if let Some(parent) = stack.last_mut() {
                    let kind = current.node.kind();
                    if kind == K::InlineDocumentExpression.into()
                        || kind == K::BlockDocumentExpression.into()
                    {
                        parent.replace(super::yumark::suspend(current.finish()).into());
                    } else if kind == K::YmDoc.into()
                        && parent.node.kind() != K::YmInlineGroup.into()
                        && current
                            .node
                            .children()
                            .any(|c| c.kind() == K::YmInlineGroup.into())
                    {
                        parent.replace(bracket_text(current.finish()).into());
                    } else if kind == K::YmInlineCode.into() {
                        parent.replace(super::yumark::inline_code(current.finish()).into());
                    } else if kind == K::YmEmphasis.into() || kind == K::YmStrong.into() {
                        parent.replace(super::yumark::emphasis(current.finish()).into());
                    } else if kind == K::YmInlineLink.into() {
                        parent.replace(super::yumark::inline_link(current.finish()).into());
                    } else if kind == K::YmQuoteBlock.into()
                        || kind == K::YmSubtitle.into()
                        || kind == K::YmAttribution.into()
                    {
                        parent.replace(super::yumark::block_call(current.finish()).into());
                    } else if kind == K::YmListItem.into() {
                        parent.replace(super::yumark::list_item(current.finish()).into());
                    } else if kind == K::YmCodeFence.into() {
                        parent.replace(super::yumark::code_fence(current.finish()).into());
                    } else if kind == K::YmHeading.into() {
                        parent.replace(super::yumark::heading(current.finish()).into());
                    } else if kind == K::YmMy.into() {
                        parent.replace(super::yumark::definition(current.finish()).into());
                    } else if kind == K::YmInlineRef.into() || kind == K::YmInlineApply.into() {
                        let command = parent.node.kind() == K::YmCommand.into();
                        parent.replace(super::yumark::embed(current.finish(), command).into());
                    } else if kind == K::CaseExpression.into() && subjectless_case(current.node) {
                        parent.replace(case_function(current.finish()).into());
                    } else if current.run_call {
                        let text = &source[current.start..offset];
                        parent.replace(reference::project(current.finish(), text).into());
                    } else if !current.edits.is_empty() {
                        parent.replace(current.finish().into());
                    }
                } else {
                    // Projection can introduce an identifier. Use this
                    // negative index only for an unchanged occurrence tree.
                    sites.control_names |= !current.edits.is_empty();
                    break Node::new_root(current.finish());
                }
            }
        }
    };
    // ProgramPaths.requested_iff. An executable standard module
    // needs declaration slots even if no unqualified names are used.
    for start in program_heads {
        if let Some(token) = root.token_at_offset(start).right_biased()
            && let Some(head) = token.parent()
            && let Some(module) = super::prelude::ScriptModule::qualified(&head)
            && !sites.programs.contains(&module)
        {
            sites.programs.push(module);
        }
    }
    // Load before solving the first group, including callers that use
    // only a qualified name. A method or list::map needs no dictionary.
    for start in qualified {
        if let Some(t) = root.token_at_offset(start).right_biased()
            && let Some(tail) = t.parent()
            && tail
                .next_sibling()
                .is_some_and(|n| matches!(n.kind(), K::PathTail | K::TypePathTail))
            && let Some(data) = tail.prev_sibling()
            && matches!(data.kind(), K::PathTail | K::TypePathTail)
            && match data.kind() {
                K::PathTail => data.prev_sibling().is_some_and(|n| {
                    n.kind() == K::IdentifierExpression
                        && super::identifier(&n).as_deref() == Ok("std")
                }),
                K::TypePathTail if data.prev_sibling().is_none() => {
                    data.parent().is_some_and(|n| {
                        n.kind() == K::TypeExpression
                            && super::identifier(&n).as_deref() == Ok("std")
                    })
                }
                _ => false,
            }
        {
            let path = match (super::identifier(&data).as_deref(), t.text()) {
                (Ok("control"), "task") => "std::control::task",
                (Ok("data"), "map") => "std::data::map",
                (Ok("data"), "json") => "std::data::json",
                (Ok("data"), "set") => "std::data::set",
                (Ok("io"), "process") => "std::io::process",
                (Ok("io"), "http") => "std::io::http",
                (Ok("io"), "env") => "std::io::env",
                (Ok("window"), "host") => "std::window::host",
                (Ok("text"), "regex") => "std::text::regex",
                _ => continue,
            };
            if !sites.local_libraries.contains(&path) {
                sites.local_libraries.push(path);
            }
        }
    }
    sites.pattern_type_starts = Some(annotations.into());
    let surface = Surface {
        root,
        sites,
        handlers,
        flow,
        args,
        float_rows,
        hdf5,
        read_stream,
        time,
        files,
        net,
        config,
        testing,
        math,
        math_type,
    };
    Ok((surface, index))
}

// §4.5. Each written type has its own namespace. Inferred joins of
// expressions do not pass through this check.
fn check_tag_names(tags: &GreenNodeData, start: usize) -> Result<(), Diagnostic> {
    let mut seen = std::collections::HashSet::new();
    for tag in Node::new_root(tags.to_owned()).children() {
        let Some(name) = super::tokens(&tag).find(|t| t.kind() == K::Identifier) else {
            continue;
        };
        if !seen.insert(name.text().to_owned()) {
            let mut error = super::error(&tag, Cause::Duplicate(name.text().to_owned()));
            let range = name.text_range();
            error.range = start + usize::from(range.start())..start + usize::from(range.end());
            return Err(error);
        }
        // The current structural tag representation carries one payload.
        // Never publish a type that silently drops further written slots.
        if let Some(extra) = tag.children().nth(1) {
            let mut error = super::unsupported(&extra);
            error.range = start + error.range.start..start + error.range.end;
            return Err(error);
        }
    }
    Ok(())
}

// SiteContext.site_exact. The parent frame answers both tests before
// the current node changes the scope inherited by its children.
#[derive(Clone, Copy, Default)]
struct Scope {
    binding_pattern: bool,
    in_member: bool,
}

impl Scope {
    fn push(mut self, kind: rowan::SyntaxKind) -> Self {
        if kind == K::BindingHeader.into() || kind == K::LambdaExpression.into() {
            self.binding_pattern = true;
        } else if kind == K::CaseArm.into()
            || kind == K::CatchArm.into()
            || kind == K::OperatorChain.into()
        {
            self.binding_pattern = false;
        } else if kind == K::DeclarationCompanion.into()
            || kind == K::ActDeclaration.into()
            || kind == K::CastDeclaration.into()
        {
            self.in_member = true;
        }
        self
    }
}

// A pattern of just this name can be a test instead of a binder.
fn tested_name(word: &str) -> bool {
    matches!(word, "true" | "false" | "nil")
}

// The spellings of §3b that can leave a value out. A constructor opened by
// the program has no spelling of its own; its scope asks for the check.
fn may_miss(node: &GreenNodeData, stack: &[Frame<'_>]) -> bool {
    let kind = node.kind();
    if kind == K::IntegerPattern.into()
        || kind == K::RangePattern.into()
        || kind == K::ListPattern.into()
        || kind == K::PatternPathTail.into()
    {
        return true;
    }
    if kind == K::StringLiteral.into() {
        return stack
            .last()
            .is_some_and(|f| f.node.kind() == K::Pattern.into());
    }
    if kind == K::IdentifierPattern.into() {
        return super::spellings(node).any(|(_, word)| tested_name(word));
    }
    // The outer application of a binding head defines a function.
    (kind == K::PatternCallTail.into() || kind == K::PatternMlApplicationTail.into())
        && stack
            .len()
            .checked_sub(2)
            .is_none_or(|i| stack[i].node.kind() != K::BindingHeader.into())
}

// §3b.1 / Fresh.Binders.exact_scan: a product binding introduces a set of
// distinct keys even in a body that is never called. Only the binding head
// is one pattern path; formal stages and separate bindings have their own scopes.
// Return whether the head also needs a §3b.5 check in its own scope.
fn check_binding_head(pattern: &GreenNodeData, start: usize) -> Result<bool, Diagnostic> {
    let head = pattern.children().find_map(NodeOrToken::into_node);
    if head.is_some_and(|h| {
        h.kind() == K::ParenthesizedPattern.into() || h.kind() == K::RecordPattern.into()
    }) && let Err(mut error) = super::binders::distinct(&Node::new_root(pattern.to_owned()))
        && matches!(error.cause, Cause::Duplicate(_))
    {
        // The detached pattern retains the original bytes but starts at zero.
        error.range = start + error.range.start..start + error.range.end;
        return Err(error);
    }
    Ok(head.is_some_and(|h| {
        h.kind() == K::ListPattern.into()
            || h.kind() == K::ParenthesizedPattern.into()
                && !super::spellings(h).any(|(kind, _)| kind == K::Comma)
    }))
}

// §3.7. Only the checked, unlabeled form has exactly the case keyword
// and its block. The empty, unspellable parameter cannot capture a
// source name, and no source range moves.
fn subjectless_case(case: &GreenNodeData) -> bool {
    let mut children = case.children();
    matches!(children.next(), Some(NodeOrToken::Token(t)) if t.kind() == K::CaseKw.into())
        && matches!(children.next(), Some(NodeOrToken::Node(n)) if n.kind() == K::CaseBlock.into())
        && children.next().is_none()
}

fn case_function(case: GreenNode) -> GreenNode {
    let token = |kind: K| Element::Token(GreenToken::new(kind.into(), ""));
    let node = |kind: K, children: Vec<Element>| GreenNode::new(kind.into(), children);
    let value = node(K::IdentifierExpression, vec![token(K::Identifier)]);
    let subject = node(
        K::CaseScrutinee,
        vec![node(K::OperatorChain, vec![value.into()]).into()],
    );
    let mut children = case.children().map(|child| child.to_owned());
    let keyword = children.next().expect("checked subjectless case keyword");
    let block = children.next().expect("checked subjectless case block");
    let case = node(K::CaseExpression, vec![keyword, subject.into(), block]);
    let body = node(K::OperatorChain, vec![case.into()]);
    node(
        K::LambdaExpression,
        vec![
            token(K::Backslash),
            token(K::Identifier),
            token(K::Arrow),
            body.into(),
        ],
    )
}

// Bare [text] groups have visible delimiters. Splice their contents into
// the enclosing document before packing, so embedded references still have
// one flat sequence of ordinals. Stop at calls, links and their arguments.
fn bracket_text(doc: GreenNode) -> GreenNode {
    let mut stack = vec![doc.children()];
    let mut pieces = Vec::new();
    while let Some(children) = stack.last_mut() {
        match children.next() {
            None => {
                stack.pop();
            }
            Some(NodeOrToken::Node(n))
                if n.kind() == K::YmInlineGroup.into() || n.kind() == K::YmDoc.into() =>
            {
                stack.push(n.children());
            }
            Some(NodeOrToken::Token(t))
                if t.kind() == K::LBracket.into() || t.kind() == K::RBracket.into() =>
            {
                pieces.push(GreenToken::new(K::YmText.into(), t.text()).into());
            }
            Some(part) => pieces.push(part.to_owned()),
        }
    }
    GreenNode::new(doc.kind(), pieces)
}

// Only the immediate manuscript declares names. Stop at the first
// intervening quotation, inline formula or embedded Yulang expression.
fn declaration_site(stack: &[Frame<'_>]) -> bool {
    let mut path = stack.iter().rev().map(|f| f.node.kind());
    let direct_display: [rowan::SyntaxKind; 3] =
        [K::YmInlineRef, K::YmDoc, K::Manuscript].map(Into::into);
    let document: [rowan::SyntaxKind; 2] = [K::YmDoc, K::Manuscript].map(Into::into);
    match path.next() {
        Some(k) if k == K::YmHeading.into() => path.take(2).eq(document),
        Some(k) if k == K::BlockMathExpression.into() => path.take(3).eq(direct_display),
        Some(k) if k == K::YmInlineRef.into() => {
            let mut owners = path.skip_while(|&k| k == K::MathGroup.into());
            match owners.next() {
                Some(k) if k == K::YmCommand.into() => owners.take(2).eq(document),
                Some(k) if k == K::MathBody.into() => {
                    // Only the unqualified short form \label:name.
                    owners.next() == Some(K::BlockMathExpression.into())
                        && owners.take(3).eq(direct_display)
                        && stack.last().unwrap().node.children().all(|c| match c {
                            NodeOrToken::Token(t) => {
                                t.kind() != K::Identifier.into() || t.text() == "label"
                            }
                            NodeOrToken::Node(_) => false,
                        })
                }
                _ => false,
            }
        }
        _ => false,
    }
}

// A standalone doc in a block has a Statement wrapper. Leaving an
// empty Statement behind would manufacture an extra expression.
fn documentation(node: &GreenNodeData) -> bool {
    node.kind() == K::DocCommentDeclaration.into()
        || node.kind() == K::Statement.into()
            && node
                .children()
                .find_map(NodeOrToken::into_node)
                .is_some_and(|n| n.kind() == K::DocCommentDeclaration.into())
}

type Element = NodeOrToken<GreenNode, GreenToken>;

// Copy only paths to documentation, once per parent even for long
// sequences of documented declarations. The stack is independent of
// the host call stack. Ordinary source retains its original green root.
struct Frame<'a> {
    node: &'a GreenNodeData,
    rest: Children<'a>,
    edits: Vec<(usize, Element)>,
    start: usize,
    run_call: bool,
    scope: Scope,
}

impl<'a> Frame<'a> {
    fn new(node: &'a GreenNodeData, start: usize, parent: Scope) -> Self {
        Self {
            node,
            rest: node.children(),
            edits: Vec::new(),
            start,
            run_call: false,
            scope: parent.push(node.kind()),
        }
    }

    fn replace(&mut self, replacement: Element) {
        self.edits.push((
            self.node.children().len() - self.rest.len() - 1,
            replacement,
        ));
    }

    fn finish(self) -> GreenNode {
        if self.edits.is_empty() {
            return self.node.to_owned();
        }
        let mut edits = self.edits.into_iter().peekable();
        GreenNode::new(
            self.node.kind(),
            self.node.children().enumerate().map(|(i, child)| {
                edits
                    .next_if(|(j, _)| *j == i)
                    .map_or_else(|| child.to_owned(), |(_, v)| v)
            }),
        )
    }
}
