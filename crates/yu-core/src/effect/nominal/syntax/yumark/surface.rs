//! Project quotes into ordinary lambdas without changing byte positions.
//! The apostrophe cannot be spelled as a source identifier. Nested quotes
//! introduce independent bindings, just as nested lambdas do.
use super::super::{K, Node};
use rowan::{GreenNode, GreenToken, NodeOrToken};

pub(in super::super) const FORMAT: &str = "'";

pub(in super::super) fn suspend(n: GreenNode) -> GreenNode {
    let mut children = n.children();
    let mut lambda = Vec::new();
    for child in children.by_ref() {
        // A trailing block starts directly with the opening brace.
        if child.kind() == K::Apostrophe.into()
            || child.kind() == K::LBrace.into()
            || child.kind() == K::YmQuotePrefix.into()
            || child.kind() == K::LBracket.into()
            || child.kind() == K::Colon.into()
        {
            lambda.push(GreenToken::new(K::Identifier.into(), FORMAT).into());
            break;
        }
        lambda.push(child.to_owned());
    }
    lambda.push(
        GreenNode::new(
            n.kind(),
            children.map(|x| match x {
                NodeOrToken::Node(doc)
                    if doc.kind() == K::YmDoc.into() && doc.children().len() > FANOUT =>
                {
                    pack(doc).into()
                }
                _ => x.to_owned(),
            }),
        )
        .into(),
    );
    GreenNode::new(K::LambdaExpression.into(), lambda)
}

type Part = NodeOrToken<GreenNode, GreenToken>;

fn finish_call(parts: &mut Vec<Part>, pending: &mut Vec<Part>) {
    if !pending.is_empty() {
        parts.push(GreenNode::new(K::CallTail.into(), pending.drain(..)).into());
    }
}

// Both spellings use the same call groups (CommandArguments.order).
// A postfix name has a zero-width head. Leave its written tokens after
// the suspended left operand so every source offset stays unchanged.
pub(in super::super) fn embed(n: GreenNode, line_command: bool) -> GreenNode {
    let mut children = n.children().peekable();
    let mut parts = Vec::new();
    let postfix = n.kind() == K::YmInlineApply.into();
    if postfix {
        let mut left = Vec::new();
        while let Some(c) = children.next_if(|c| c.kind() != K::Colon.into()) {
            left.push(c.to_owned());
        }
        parts.push(arg(suspend(GreenNode::new(
            K::InlineDocumentExpression.into(),
            left,
        ))));
    }
    let mut pending = Vec::new();
    let mut registration = Vec::new();
    for child in children {
        match child {
            // A chapter carries a module route instead of a value argument.
            NodeOrToken::Node(tree) if tree.kind() == K::UseTree.into() => return n,
            NodeOrToken::Node(head) if head.kind() == K::YmInlineApplyHead.into() => {
                parts.extend(head.children().map(|x| x.to_owned()));
            }
            NodeOrToken::Token(t) if t.kind() == K::Identifier.into() => {
                parts.push(
                    GreenNode::new(K::IdentifierExpression.into(), [child.to_owned()]).into(),
                );
            }
            NodeOrToken::Token(t) if line_command && t.kind() == K::Colon.into() => {
                // The colon supplies the byte for the suspended format parameter.
                registration.push(GreenToken::new(K::Identifier.into(), FORMAT).into());
            }
            NodeOrToken::Token(t) if line_command && t.kind() == K::YmText.into() => {
                registration.push(register(t.text()).into());
            }
            NodeOrToken::Token(_) if !registration.is_empty() => {
                registration.push(child.to_owned())
            }
            NodeOrToken::Token(t) if t.kind() == K::YmText.into() => {
                parts.push(text(t.text()));
            }
            NodeOrToken::Node(list)
                if list.kind() == K::YmYulangArgs.into()
                    || list.kind() == K::YmInlineApplyArgs.into() =>
            {
                finish_call(&mut parts, &mut pending);
                pending.extend(list.children().map(|c| c.to_owned()));
                // An empty list supplies unit even before a document.
                if !pending.iter().any(|c| matches!(c, NodeOrToken::Node(_))) {
                    finish_call(&mut parts, &mut pending);
                }
            }
            NodeOrToken::Node(body) if body.kind() == K::LambdaExpression.into() => {
                let lambda = if registration.is_empty() {
                    child.to_owned()
                } else {
                    labelled(std::mem::take(&mut registration), body).into()
                };
                pending.push(GreenNode::new(K::OperatorChain.into(), [lambda]).into());
            }
            NodeOrToken::Token(t)
                if !pending.is_empty()
                    && (t.kind() == K::Whitespace.into() || t.kind() == K::Newline.into()) =>
            {
                pending.push(child.to_owned());
            }
            _ => {
                finish_call(&mut parts, &mut pending);
                parts.push(child.to_owned());
            }
        }
    }
    finish_call(&mut parts, &mut pending);
    if postfix {
        return command(K::Colon, parts);
    }
    let chain = GreenNode::new(K::OperatorChain.into(), parts);
    GreenNode::new(n.kind(), [chain.into()])
}

// The private companion call has exactly the width of the written name.
// Only the first document gets the registration, including a caption title.
fn register(name: &str) -> GreenNode {
    let head = GreenNode::new(
        K::IdentifierExpression.into(),
        [GreenToken::new(K::Identifier.into(), name).into()],
    );
    let tail = GreenNode::new(
        K::PathTail.into(),
        [GreenToken::new(K::YmBackslash.into(), "").into()],
    );
    let unit = GreenNode::new(K::CallTail.into(), []);
    let call = GreenNode::new(
        K::OperatorChain.into(),
        [head.into(), tail.into(), unit.into()],
    );
    GreenNode::new(K::Statement.into(), [call.into()])
}

fn labelled(mut prefix: Vec<Part>, lambda: &rowan::GreenNodeData) -> GreenNode {
    let mut block = prefix.split_off(1);
    // Restore the opening delimiter consumed by suspend(). A caption
    // posts when the title is drawn, before any part of the body.
    let inline = lambda
        .children()
        .any(|c| c.kind() == K::InlineDocumentExpression.into());
    let (kind, opening) = if inline {
        (K::LBracket, "[")
    } else {
        (K::LBrace, "{")
    };
    block.push(GreenToken::new(kind.into(), opening).into());
    block.push(
        GreenNode::new(
            K::Statement.into(),
            lambda.children().skip(1).map(|c| c.to_owned()),
        )
        .into(),
    );
    prefix.push(GreenNode::new(K::BracedStatementBlockExpression.into(), block).into());
    GreenNode::new(K::LambdaExpression.into(), prefix)
}

// This is the private, post-parse projection. The parser and recovery
// still see a flat document. A replacement copies at most 32 children
// per document level. JoinInline never sees these storage boundaries.
const FANOUT: usize = 32;

fn pack(doc: &rowan::GreenNodeData) -> GreenNode {
    let mut layer = doc.children().map(|e| e.to_owned()).collect::<Vec<_>>();
    while layer.len() > FANOUT {
        let mut next = Vec::with_capacity(layer.len().div_ceil(FANOUT));
        let mut items = layer.into_iter();
        while items.len() > 0 {
            let group = GreenNode::new(doc.kind(), items.by_ref().take(FANOUT));
            next.push(NodeOrToken::Node(group));
        }
        layer = next;
    }
    GreenNode::new(doc.kind(), layer)
}

// pack fills every group except the rightmost group at each level.
// Hence the path from the outer YmDoc spells the ordinal in base FANOUT.
// Never use shifted byte offsets as an index into a previous revision.
pub(in super::super) fn piece_index(doc: &Node, id: &Node) -> Option<u32> {
    let reference = id.parent()?.parent()?;
    if reference.kind() != K::YmInlineRef {
        return None;
    }
    ordinal(doc, reference.parent()?, reference.index())
}

pub(in super::super) fn ordinal(doc: &Node, mut group: Node, child: usize) -> Option<u32> {
    let mut index = child as u64;
    let mut stride = FANOUT as u64;
    if group.kind() != K::YmDoc {
        return None;
    }
    while let Some(parent) = group.parent() {
        if parent.kind() != K::YmDoc {
            if parent != *doc {
                return None;
            }
            return u32::try_from(index).ok();
        }
        index += group.index() as u64 * stride;
        stride *= FANOUT as u64;
        group = parent;
    }
    None
}

// A document binding has its own statement parent. This keeps adjacent
// definitions out of each other's recursive group. Preserve every source
// byte, including the slash and the optional terminator.
pub(in super::super) fn definition(n: GreenNode) -> GreenNode {
    let mut header = Vec::new();
    let mut body = Vec::new();
    for child in n.children() {
        match child {
            NodeOrToken::Node(h) if h.kind() == K::YmMyBindingHead.into() => {
                header.extend(h.children().map(|it| it.to_owned()));
            }
            NodeOrToken::Node(b) if b.kind() == K::YmMyExpressionBody.into() => {
                let mut it = b.children();
                header.extend(it.next().map(|c| c.to_owned()));
                body.extend(it.map(|c| c.to_owned()));
            }
            // suspend already turned the braced or indented document
            // into a lambda. Give it the same RHS as an explicit quote.
            NodeOrToken::Node(b) if b.kind() == K::LambdaExpression.into() => {
                body.push(GreenNode::new(K::OperatorChain.into(), [child.to_owned()]).into());
            }
            _ if !body.is_empty() => body.push(child.to_owned()),
            _ => header.push(child.to_owned()),
        }
    }
    let binding = GreenNode::new(
        K::BindingStatement.into(),
        [
            GreenNode::new(K::BindingHeader.into(), header).into(),
            GreenNode::new(K::BindingBody.into(), body).into(),
        ],
    );
    let stmt = GreenNode::new(K::Statement.into(), [binding.into()]);
    GreenNode::new(K::YmMy.into(), [stmt.into()])
}

// A projected head occupies no bytes. Its marker identifies the implicit
// heading command or the postfix name kept at its original source offset.
fn command(marker: K, args: Vec<NodeOrToken<GreenNode, GreenToken>>) -> GreenNode {
    let head = GreenNode::new(
        K::IdentifierExpression.into(),
        [GreenToken::new(marker.into(), "").into()],
    );
    let mut parts = vec![head.into()];
    parts.extend(args);
    let chain = GreenNode::new(K::OperatorChain.into(), parts);
    GreenNode::new(K::YmInlineRef.into(), [chain.into()])
}

fn arg(value: GreenNode) -> NodeOrToken<GreenNode, GreenToken> {
    let chain = GreenNode::new(K::OperatorChain.into(), [value.into()]);
    GreenNode::new(K::MlArgument.into(), [chain.into()]).into()
}

fn text(value: &str) -> NodeOrToken<GreenNode, GreenToken> {
    arg(GreenNode::new(
        K::StringLiteral.into(),
        [GreenToken::new(K::StringText.into(), value).into()],
    ))
}

// Keep the sibling groups in the projected tree. The list marker
// represents a record literal. Its trailing space supplies the byte for
// the inline document's format parameter, just as in a line command.
pub(in super::super) fn list_item(n: GreenNode) -> GreenNode {
    let mut item = Vec::new();
    let mut call = Vec::new();
    let mut args = Vec::new();
    for part in n.children() {
        match part {
            NodeOrToken::Token(t) if t.kind() == K::YmListMarker.into() => {
                let marker = GreenToken::new(t.kind(), t.text().strip_suffix(' ').unwrap());
                args.push(arg(GreenNode::new(t.kind(), [marker.into()])));
            }
            NodeOrToken::Node(body) if body.kind() == K::YmListItemBody.into() => {
                let open = GreenToken::new(K::LBracket.into(), " ");
                let inline = GreenNode::new(
                    K::InlineDocumentExpression.into(),
                    std::iter::once(open.into())
                        .chain(body.children().map(|x| x.to_owned()))
                        .collect::<Vec<_>>(),
                );
                args.push(arg(suspend(inline)));
                call.push(command(K::YmListMarker, std::mem::take(&mut args)).into());
            }
            NodeOrToken::Node(child) if child.kind() == K::YmList.into() => {
                item.push(part.to_owned())
            }
            _ => call.push(part.to_owned()),
        }
    }
    item.insert(0, GreenNode::new(K::YmCommand.into(), call).into());
    GreenNode::new(n.kind(), item)
}

/// Use a literal operand as for a listing. Delimiters retain their
/// widths in the projection, even when the body is empty.
pub(in super::super) fn inline_code(n: GreenNode) -> GreenNode {
    let body = n.children().find_map(|part| {
        let t = part.into_token()?;
        (t.kind() == K::YmText.into()).then(|| t.text())
    });
    let delimiter = || GreenToken::new(K::Whitespace.into(), "`").into();
    command(
        K::YmInlineCode,
        vec![delimiter(), text(body.unwrap_or("")), delimiter()],
    )
}

/// The parser already distinguishes emphasis from both math and literal
/// stars. Pass its nested document to the ordinary scoped emph / strong
/// command. Keep one byte of the opener for suspend's format parameter.
pub(in super::super) fn emphasis(n: GreenNode) -> GreenNode {
    let strong = n.kind() == K::YmStrong.into();
    let marker = if strong {
        K::YmStrongMarker
    } else {
        K::YmEmphasisMarker
    };
    let mut parts = vec![];
    let mut open = true;
    for child in n.children() {
        if child.kind() != marker.into() {
            parts.push(child.to_owned());
        } else if open {
            if strong {
                parts.push(GreenToken::new(K::Whitespace.into(), "*").into());
            }
            parts.push(GreenToken::new(K::LBracket.into(), "*").into());
            open = false;
        } else {
            parts.push(GreenToken::new(K::RBracket.into(), if strong { "**" } else { "*" }).into());
        }
    }
    let inline = GreenNode::new(K::InlineDocumentExpression.into(), parts);
    command(marker, vec![arg(suspend(inline))])
}

// The closing marker has the same indentation as the opener. Keep one
// such prefix as trivia per line, including in nested block arguments.
// Extra spaces and tabs belong to the program. The projected tree still
// spells the source byte for byte, so diagnostics retain their offsets.
fn fence_text(value: &str, margin: &str) -> Part {
    if margin.is_empty() {
        return text(value);
    }
    let mut parts = Vec::new();
    for line in value.split_inclusive('\n') {
        let body = if let Some(body) = line.strip_prefix(margin) {
            parts.push(GreenToken::new(K::Whitespace.into(), margin).into());
            body
        } else {
            line
        };
        parts.push(GreenToken::new(K::StringText.into(), body).into());
    }
    arg(GreenNode::new(K::StringLiteral.into(), parts))
}

/// A fenced listing has two literal operands. Retain all delimiter bytes
/// as trivia so an edit in the following paragraph still has the right
/// source range. Never reinterpret code, quotes, or escapes as expressions.
pub(in super::super) fn code_fence(n: GreenNode) -> GreenNode {
    let mut parts = Vec::new();
    let mut has_body = false;
    let mut markers = 0;
    let mut children = n.children().peekable();
    while let Some(part) = children.next() {
        match part {
            NodeOrToken::Node(info) if info.kind() == K::YmCodeFenceInfo.into() => {
                parts.push(text(&info.to_string()));
            }
            NodeOrToken::Token(body) if body.kind() == K::YmCodeFenceText.into() => {
                let margin = match children.peek() {
                    Some(NodeOrToken::Token(t)) if t.kind() == K::Whitespace.into() => t.text(),
                    _ => "",
                };
                parts.push(fence_text(body.text(), margin));
                has_body = true;
            }
            NodeOrToken::Token(t) if t.kind() == K::YmFenceMarker.into() => {
                markers += 1;
                if markers == 2 && !has_body {
                    parts.push(text(""));
                }
                parts.push(GreenToken::new(K::Whitespace.into(), t.text()).into());
            }
            NodeOrToken::Token(t)
                if t.kind() == K::Newline.into() || t.kind() == K::Whitespace.into() =>
            {
                parts.push(part.to_owned());
            }
            _ => return n.clone(),
        }
    }
    if markers != 2 {
        return n;
    }
    let call = command(K::YmFenceMarker, parts);
    GreenNode::new(K::YmCommand.into(), [call.into()])
}

// The parser has already delimited the argument and suspend has bound
// its format. Keep the indentation outside that argument.
pub(in super::super) fn block_call(n: GreenNode) -> GreenNode {
    let args = n
        .children()
        .map(|part| match part {
            NodeOrToken::Node(body) => arg(body.to_owned()),
            _ => part.to_owned(),
        })
        .collect();
    let marker = <yu_syntax::YulangLanguage as rowan::Language>::kind_from_raw(n.kind());
    GreenNode::new(K::YmCommand.into(), [command(marker, args).into()])
}

// [label](destination) keeps the label first, so nested expressions retain
// their original byte positions. A destination is always a literal string.
pub(in super::super) fn inline_link(n: GreenNode) -> GreenNode {
    let mut parts = n.children();
    let mut label = Vec::new();
    for part in parts.by_ref() {
        label.push(part.to_owned());
        if part.kind() == K::RBracket.into() {
            break;
        }
    }
    let inline = GreenNode::new(K::InlineDocumentExpression.into(), label);
    let mut args = vec![arg(suspend(inline))];
    let mut address = false;
    for part in parts {
        if let NodeOrToken::Token(t) = part
            && t.kind() == K::YmText.into()
        {
            address = true;
            args.push(text(t.text()));
        } else {
            if !address && part.kind() == K::RParen.into() {
                args.push(text(""));
            }
            args.push(GreenToken::new(K::Whitespace.into(), &part.to_string()).into());
        }
    }
    command(K::YmInlineLink, args)
}

pub(in super::super) fn heading(n: GreenNode) -> GreenNode {
    let mut parts = Vec::new();
    let mut named = false;
    let mut titled = false;
    for c in n.children() {
        if c.kind() == K::YmHeadingMarker.into() {
            parts.push(arg(GreenNode::new(
                K::IntegerLiteral.into(),
                [c.to_owned()],
            )));
        } else if let NodeOrToken::Token(t) = c
            && t.kind() == K::Identifier.into()
        {
            named = true;
            parts.push(text(t.text()));
        } else if let NodeOrToken::Token(t) = c
            && t.kind() == K::YmText.into()
        {
            if !named {
                parts.push(text(""));
            }
            // Keep the original title token and byte width until evaluation.
            // A heading's identifier remains an ordinary literal.
            parts.push(arg(GreenNode::new(K::StringLiteral.into(), [c.to_owned()])));
            titled = true;
        } else {
            parts.push(c.to_owned());
        }
    }
    if !titled {
        if !named {
            parts.push(text(""));
        }
        parts.push(text(""));
    }
    command(K::YmHeadingMarker, parts)
}

// The call has an empty head in the projection so its operands retain
// their exact byte ranges. Report the source spelling on lookup errors.
pub(in super::super) fn command_site(head: &Node) -> Option<rowan::TextRange> {
    if head.kind() != K::IdentifierExpression || !head.text_range().is_empty() {
        return None;
    }
    let chain = head.parent()?;
    match head.first_token()?.kind() {
        K::Colon => super::super::tokens(&chain)
            .find(|t| t.kind() == K::Identifier)
            .map(|t| t.text_range()),
        K::YmListMarker => chain
            .descendants()
            .find(|n| n.kind() == K::YmListMarker)
            .map(|n| n.text_range()),
        K::YmHeadingMarker => chain
            .descendants()
            .find(|n| n.kind() == K::IntegerLiteral)
            .map(|n| n.text_range()),
        K::YmFenceMarker
        | K::YmInlineCode
        | K::YmEmphasisMarker
        | K::YmStrongMarker
        | K::YmInlineLink
        | K::YmSubtitle
        | K::YmQuoteBlock
        | K::YmAttribution => Some(chain.text_range()),
        _ => None,
    }
}
