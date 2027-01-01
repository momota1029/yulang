//! Surface entries for closed enum cases, callback fields and local handlers.
//! Unsupported forms are reported before handing operands to the VM.
use super::{Error, Program, Source};
use std::{ops::Range, sync::Arc};
use yu_syntax::{
    SyntaxDiagnostic, SyntaxDiagnosticCause, SyntaxEnvironment, SyntaxKind as K,
    SyntaxNode as Node, SyntaxToken, parse_file, scan_header,
};

mod access;
mod acts;
mod aliases;
mod binders;
mod branch;
mod callbacks;
mod case_table;
pub mod cases;
mod declarations;
mod expressions;
mod fields;
mod format;
mod guidance;
mod list;
pub mod local;
mod message;
mod modules;
mod operators;
mod patterns;
mod prelude;
#[cfg(not(target_family = "wasm"))]
pub mod realm;
mod roles;
mod scalar;
pub mod script;
mod surface;
pub mod yumark;
pub use callbacks::Receiver;
pub use fields::{Argument, FieldError};
pub use modules::ModuleError;
pub use prelude::Prelude;

pub struct Checked {
    pub program: Program,
    /// Byte ranges of arms shadowed by earlier unguarded patterns.
    pub unreachable: Vec<Range<usize>>,
}

/// A module's source as it was read during this compilation.
/// Keep the text and its path together so an excerpt never reopens a file.
#[derive(Clone, PartialEq, Eq)]
pub struct SourceFile(Arc<(std::path::PathBuf, Arc<str>)>);

impl SourceFile {
    /// Exact revision read while resolving the entry file.
    pub fn text(&self) -> &str {
        &self.0.1
    }
}

impl std::ops::Deref for SourceFile {
    type Target = std::path::Path;

    fn deref(&self) -> &Self::Target {
        &self.0.0
    }
}

impl std::fmt::Debug for SourceFile {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.0.fmt(f)
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct Diagnostic {
    /// Set for diagnostics originating in an out-of-line child module.
    pub source: Option<SourceFile>,
    pub range: Range<usize>,
    pub cause: Cause,
    /// The constructor of a missing case or a named value that lacks Display.
    pub constructor: Option<Box<str>>,
    /// The source name of an operation that no handler receives.
    pub operation: Option<Box<str>>,
    /// Evidence for an incompatible shape, if the failing edge is known.
    pub shape: Option<Box<ShapeMismatch>>,
    pub origins: Option<Box<TypeOrigins>>,
    // Preserve the parser's primary expectation without retaining the CST
    // or changing the Syntax cause used by the REPL for continuation.
    // An Arity cause keeps the written type's argument counts here.
    syntax_detail: Option<Box<SyntaxDetail>>,
}

#[derive(Debug, PartialEq, Eq)]
enum SyntaxDetail {
    Expected(yu_syntax::ExpectedSyntax),
    Message(&'static str),
    ConflictingFixity(Box<str>),
    TypeArguments {
        head: Box<str>,
        takes: usize,
        written: usize,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeOrigins {
    pub expected: TypeOrigin,
    pub actual: TypeOrigin,
    /// The callee whose parameter directly imposed this requirement.
    pub callee: Option<TypeOrigin>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeOrigin {
    pub source: Option<SourceFile>,
    pub range: Range<usize>,
    pub kind: OriginKind,
    pub ty: String,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OriginKind {
    TypeAnnotation,
    Expression,
    Requirement,
}

impl OriginKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::TypeAnnotation => "type-annotation",
            Self::Expression => "expression",
            Self::Requirement => "requirement",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShapeMismatch {
    pub actual: String,
    pub required: String,
    /// Independent requirement on the argument of the same application.
    pub related: Option<Box<ShapeMismatch>>,
}

impl std::fmt::Display for ShapeMismatch {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "type shape `{}` is not compatible with required shape `{}`",
            self.actual, self.required
        )
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Cause {
    Syntax,
    UnknownInfix(Box<str>),
    CyclicInfixReference(Box<str>),
    ShallowStringLine {
        actual: usize,
        expected: usize,
    },
    MissingYumarkBody {
        colon: usize,
        header: Box<str>,
    },
    ModuleLoad(Box<ModuleError>),
    Unsupported(K),
    Duplicate(String),
    Ambiguous(String),
    UnresolvedMethod(String),
    UnresolvedResult(String),
    ValueMember(String),
    MissingImpl {
        method: String,
        receiver: String,
    },
    AmbiguousImpl {
        method: String,
        candidates: Vec<(String, Range<usize>)>,
    },
    Unknown(String),
    UnboundRoleRow(String),
    UnsatisfiedDerive {
        role: Box<str>,
        owner: String,
        field: String,
    },
    UnknownDeriveField {
        owner: String,
        field: String,
    },
    BeforeInitialization(String),
    WrongEnum,
    Field(FieldError),
    InconsistentTypes,
    InconsistentKinds {
        expected: Box<str>,
        actual: Box<str>,
        first: Range<usize>,
    },
    Unhandled(crate::effect::Mark),
    UnhandledLabel(String),
    UnhandledReference,
    /// An effect of a function outside the row that its type declares.
    UndeclaredEffect(String),
    NonExhaustiveCase,
    RefutableParameter,
    AlternativeBindings,
    InvalidHandler,
    InvalidConstruction,
    Arity,
    IntegerRange,
    FloatRange,
    Type(Error),
    Recursive(crate::recursive::Error),
    Branch(crate::recursive::branch::Error),
}

pub fn compile(text: Arc<str>) -> Result<Checked, Diagnostic> {
    Prelude::standard()?.compile(text)
}

fn parse(
    text: Arc<str>,
    header: Arc<yu_syntax::HeaderInfo>,
    env: Arc<SyntaxEnvironment>,
) -> Result<surface::Surface, Diagnostic> {
    let file = checked_file(text, header, env)?;
    surface::project(&file)
}

fn checked_file(
    text: Arc<str>,
    header: Arc<yu_syntax::HeaderInfo>,
    env: Arc<SyntaxEnvironment>,
) -> Result<yu_syntax::ParsedFile, Diagnostic> {
    let file = parse_file(text.clone(), header, env);
    validate(&file)?;
    Ok(file)
}

fn validate(file: &yu_syntax::ParsedFile) -> Result<(), Diagnostic> {
    let issues = syntax_issues(file)?;
    // A failed reference can also make every use of that infix malformed.
    // Keep structural errors ahead of ordinary operator conflicts.
    // The editor presents both in source order.
    if let Some(issue) = issues
        .iter()
        .find(|issue| {
            !matches!(
                issue.cause(),
                SyntaxDiagnosticCause::ConflictingOperatorFixity(_)
            )
        })
        .or_else(|| issues.first())
    {
        return Err(syntax_issue_error(issue, file.source()));
    }
    Ok(())
}

fn syntax_issues(file: &yu_syntax::ParsedFile) -> Result<Vec<SyntaxDiagnostic>, Diagnostic> {
    file.syntax_diagnostics().map_err(|failure| {
        // A failed operator-header mapping can still leave a useful CST site.
        if !matches!(failure, yu_syntax::SyntaxDiagnosticError::Structural(_))
            && let Ok(recoveries) = file.try_structural_recoveries()
            && let Some(first) = recoveries.first()
        {
            return syntax_error(first.range().clone());
        }
        syntax_error(0..file.source().len())
    })
}

fn syntax_issue_error(issue: &SyntaxDiagnostic, text: &str) -> Diagnostic {
    let mut error = syntax_error(issue.primary().clone());
    match issue.cause() {
        SyntaxDiagnosticCause::UnknownInfix(name) => {
            error.cause = Cause::UnknownInfix(name.clone())
        }
        SyntaxDiagnosticCause::CyclicInfixReference(name) => {
            error.cause = Cause::CyclicInfixReference(name.clone())
        }
        SyntaxDiagnosticCause::ConflictingOperatorFixity(c) => {
            error.syntax_detail = Some(Box::new(SyntaxDetail::ConflictingFixity(
                c.spelling().into(),
            )));
        }
        SyntaxDiagnosticCause::Structural(s) => {
            if let Some((header, insert)) = s.missing_indented_body() {
                error.range = insert..insert;
                error.cause = Cause::MissingYumarkBody {
                    colon: header.end - 1,
                    header: text[header].trim_start().into(),
                };
            } else {
                error.syntax_detail = s
                    .expectations()
                    .zip(s.primary_expectation())
                    .and_then(|(items, i)| items.get(i))
                    .copied()
                    .map(SyntaxDetail::Expected)
                    .or_else(|| s.message().map(SyntaxDetail::Message))
                    .map(Box::new);
            }
        }
    }
    error
}

fn syntax_error(range: Range<usize>) -> Diagnostic {
    Diagnostic::new(range, Cause::Syntax)
}

fn entry(root: Node, mut scope: declarations::Scope) -> Result<Checked, Diagnostic> {
    let mut statements = root.children().peekable();
    while let Some(n) = statements.next_if(|n| {
        matches!(
            n.kind(),
            K::EnumDeclaration | K::TypeDeclaration | K::StructDeclaration | K::UseDeclaration
        )
    }) {
        scope.declare(&n)?;
    }
    let statement = statements.next().ok_or_else(|| unsupported(&root))?;
    if let Some(extra) = statements.next() {
        return Err(unsupported(&extra));
    }
    let case = one(&statement, K::CaseExpression)?;
    let [scrutinee, block] = children(&case, [K::CaseScrutinee, K::CaseBlock])?;
    let (owner, subject) = scope.subject(&one(&scrutinee, K::OperatorChain)?)?;
    let (rows, unreachable) = scope.arms(owner, &block)?;
    let source = Source {
        decl: scope.decl(owner),
        subject,
        rows,
    };
    // No effect syntax is accepted here. An injected Install must not
    // acquire permissions merely by passing through this entry.
    let program = source.compile(&|_, _| false).map_err(|e| {
        let mut diagnostic = error(&case, Cause::Type(e));
        if let Cause::Type(
            Error::Missing(k) | Error::ExpectedData(k) | Error::ExpectedFunction(k),
        ) = &diagnostic.cause
        {
            diagnostic.constructor = scope.qualified(*k).map(String::into_boxed_str);
        }
        diagnostic
    })?;
    Ok(Checked {
        program,
        unreachable,
    })
}

// Use character positions within the line even when the CST span is byte-based.
struct SourceLine {
    number: usize,
    start: usize,
    indent: usize,
}

fn source_line(source: &str, offset: usize) -> SourceLine {
    let before = &source[..offset];
    let number = before.bytes().filter(|&c| c == b'\n').count() + 1;
    let start = before.rfind('\n').map_or(0, |x| x + 1);
    let indent = before[start..].chars().count();
    SourceLine {
        number,
        start,
        indent,
    }
}

// Clamp the highlighted range to the first line of a call.
fn source_span(source: &str, offset: usize, end: usize) -> String {
    use unicode_width::UnicodeWidthStr;

    let SourceLine {
        number,
        start,
        indent,
    } = source_line(source, offset);
    let line = source[start..].lines().next().unwrap_or_default();
    let column = indent + 1;
    // An insertion can be on the empty line following the last newline.
    // Keep the actual position and show the line the user was editing.
    let context = if offset == end && start > 0 && line.trim().is_empty() {
        let previous = source[..start].lines().next_back().unwrap_or_default();
        format!("    {} | {previous}\n", number - 1)
    } else {
        String::new()
    };
    // Report a character column, but place an insertion caret in terminal cells.
    let padding = if offset == end {
        source[start..offset]
            .split('\t')
            .map(|part| " ".repeat(part.width()))
            .collect::<Vec<_>>()
            .join("\t")
    } else {
        " ".repeat(indent)
    };
    let width = source[offset..end.min(start + line.len()).max(offset)]
        .trim_end()
        .chars()
        .count()
        .max(1);
    format!(
        "    --> line {number}, column {column}\n{context}    {number} | {line}\n    {} | {padding}{}",
        " ".repeat(number.to_string().len()),
        "^".repeat(width)
    )
}

impl TypeOrigins {
    /// Render type mismatches with the declaration and use sites that explain them.
    pub fn report(&self, entry: &std::path::Path, text: &str, at: &str) -> String {
        use std::fmt::Write;
        let mut result = format!(
            "type mismatch: {} is not {}\n",
            self.actual.ty, self.expected.ty
        );
        let related = [("expected", &self.expected), ("actual", &self.actual)];
        for (role, site) in related
            .into_iter()
            .chain(self.callee.iter().map(|s| ("callee", s)))
        {
            let path = site.source.as_deref().unwrap_or(entry);
            let kind = site.kind.as_str().replace('-', " ");
            if role == "callee" {
                writeln!(
                    result,
                    "note: this callee requires an argument compatible with `{}`",
                    site.ty
                )
                .unwrap();
            } else {
                writeln!(
                    result,
                    "note: {role} type comes from this {kind}: {}",
                    site.ty
                )
                .unwrap();
            }
            writeln!(result, "    {}:{:?}", path.display(), site.range).unwrap();
            if let Some(excerpt) = site.excerpt(text) {
                writeln!(result, "{excerpt}").unwrap();
            }
        }
        result.push_str(at);
        result
    }
}

impl TypeOrigin {
    pub fn excerpt(&self, entry: &str) -> Option<String> {
        let text = self.source.as_ref().map_or(entry, |s| s.0.1.as_ref());
        text.get(self.range.clone())?;
        Some(source_span(text, self.range.start, self.range.end))
    }
}

impl Diagnostic {
    pub fn new(range: Range<usize>, cause: Cause) -> Self {
        Self {
            range,
            cause,
            constructor: None,
            operation: None,
            shape: None,
            origins: None,
            source: None,
            syntax_detail: None,
        }
    }

    /// Render the original line in the file that owns the diagnostic.
    pub fn excerpt(&self, entry: &str) -> Option<String> {
        let text = self.source.as_ref().map_or(entry, SourceFile::text);
        text.get(self.range.clone())?;
        let body = source_span(text, self.range.start, self.range.end);
        if let Cause::MissingYumarkBody { colon, .. } = self.cause {
            text.get(colon..=colon)?;
            let opener = source_span(text, colon, colon + 1);
            return Some(format!("{opener}\n{body}"));
        }
        Some(body)
    }

    /// Render a related location in the same entry file as this diagnostic.
    pub fn excerpt_at(&self, text: &str, range: Range<usize>) -> Option<String> {
        if self.source.is_some() || text.get(range.clone()).is_none() {
            return None;
        }
        Some(source_span(text, range.start, range.end))
    }
}

fn error(node: &Node, cause: Cause) -> Diagnostic {
    let r = yumark::command_site(node).unwrap_or_else(|| node.text_range());
    Diagnostic::new(usize::from(r.start())..usize::from(r.end()), cause)
}

fn unsupported(node: &Node) -> Diagnostic {
    error(node, Cause::Unsupported(node.kind()))
}

// A sparse visitor asks for children in increasing element-index order.
// Keep the last requested node, without opening its successor in advance.
// Element indices distinguish adjacent zero-width recovery nodes too.
fn next_selected_child(parent: &Node, last: &mut Option<Node>, index: usize) -> Option<Node> {
    let mut child = match last.take() {
        Some(previous) => previous.next_sibling()?,
        None => parent.first_child()?,
    };
    while child.index() < index {
        child = child.next_sibling()?;
    }
    debug_assert_eq!(child.index(), index);
    *last = Some(child.clone());
    Some(child)
}

fn has_children<const N: usize>(node: &Node, kinds: [K; N]) -> bool {
    node.green()
        .children()
        .filter_map(|part| part.into_node())
        .map(|child| child.kind())
        .eq(kinds.map(Into::into))
}

// Check the complete shape before opening any cursor. In particular,
// a failed speculative read must not open the following sibling.
fn children<const N: usize>(node: &Node, kinds: [K; N]) -> Result<[Node; N], Diagnostic> {
    if !has_children(node, kinds) {
        return Err(unsupported(node));
    }
    let mut iter = node.children();
    Ok([(); N].map(|_| iter.next().expect("checked children")))
}

fn one(node: &Node, kind: K) -> Result<Node, Diagnostic> {
    if !has_children(node, [kind]) {
        return Err(unsupported(node));
    }
    Ok(node.first_child().expect("a single child"))
}

fn trivia(t: &SyntaxToken) -> bool {
    trivia_kind(t.kind())
}

fn trivia_kind(kind: K) -> bool {
    matches!(
        kind,
        K::Whitespace | K::Newline | K::LineComment | K::BlockComment
    )
}

/// Byte range of the expression or annotation, excluding surrounding trivia.
fn origin_range(node: &Node) -> Option<std::ops::Range<usize>> {
    let mut tokens = node
        .descendants_with_tokens()
        .filter_map(|e| e.into_token())
        .filter(|t| !trivia(t));
    let first = tokens.next()?.text_range();
    let end = tokens.last().map_or(first.end(), |t| t.text_range().end());
    Some(usize::from(first.start())..usize::from(end))
}

// Inspect direct token spellings without allocating Rowan cursors for
// a token, its siblings, or trivia. Keep tokens() for source locations.
fn spellings(green: &rowan::GreenNodeData) -> impl Iterator<Item = (K, &str)> {
    use rowan::Language;
    green.children().filter_map(|entry| {
        let token = entry.into_token()?;
        let kind = yu_syntax::YulangLanguage::kind_from_raw(token.kind());
        (!trivia_kind(kind)).then(|| (kind, token.text()))
    })
}

fn has_tokens<const N: usize>(node: &Node, kinds: [K; N]) -> bool {
    spellings(&node.green()).map(|(kind, _)| kind).eq(kinds)
}

fn tokens(node: &Node) -> impl Iterator<Item = SyntaxToken> {
    node.children_with_tokens()
        .filter_map(|e| e.into_token())
        .filter(|t| !trivia(t))
}

/// CST trivia can precede a quoted list element. Decode literal escapes
/// as in expressions, but never evaluate interpolation in a static token.
fn plain_string(literal: &Node) -> Result<Arc<str>, Node> {
    let mut text = String::new();
    let parts = message::with_escapes::<std::convert::Infallible>(
        literal,
        |node, _| Err(node),
        format::escape,
    )?;
    for part in parts {
        match part {
            message::Part::Text(s) => text.push_str(&s),
            message::Part::Value(value) => match value {},
        }
    }
    Ok(text.into())
}

// A nullary word operator and a value occupy the same operand position.
// §2.4 resolves explicit local bindings before the implicit prelude glob.
// Keep the CST unchanged so that an unshadowed operator keeps its fixity.
fn value_name(node: &Node) -> bool {
    matches!(node.kind(), K::IdentifierExpression | K::NullfixOperatorUse)
}

fn one_value_name(chain: &Node) -> Result<Node, Diagnostic> {
    let mut items = chain.children();
    let id = items
        .next()
        .filter(value_name)
        .ok_or_else(|| unsupported(chain))?;
    if items.next().is_some() {
        return Err(unsupported(chain));
    }
    Ok(id)
}

fn label_name(n: &Node) -> Option<String> {
    let green = n.green();
    let mut ts = spellings(&green);
    let (K::SigilIdentifier, text) = ts.next()? else {
        return None;
    };
    (ts.next().is_none() && text.starts_with('\'')).then(|| text.to_owned())
}

// Borrow from an immutable CST without allocating token cursors. Mutable
// trees, sigils and operator names still use the general expression path.
fn plain_identifier(node: &Node) -> Option<&str> {
    let std::borrow::Cow::Borrowed(green) = node.green() else {
        return None;
    };
    let mut words = spellings(green);
    let (K::Identifier, word) = words.next()? else {
        return None;
    };
    words.next().is_none().then_some(word)
}

fn identifier(node: &Node) -> Result<String, Diagnostic> {
    identifier_text(node).map(std::borrow::Cow::into_owned)
}

// Lookups can borrow even a name surrounded by punctuation. Mutable
// trees and names taken from a temporary parent need an owned spelling.
fn identifier_text(node: &Node) -> Result<std::borrow::Cow<'_, str>, Diagnostic> {
    use std::borrow::Cow;
    let green = node.green();
    if node.kind() == K::PathTail
        && green.text_len() == 0.into()
        && node
            .first_token()
            .is_some_and(|t| t.kind() == K::YmBackslash)
    {
        return Ok(yumark::REGISTER.into());
    }
    if node.kind() == K::IdentifierExpression && green.text_len() == 0.into() {
        match tokens(node).next().map(|t| t.kind()) {
            Some(K::YmHeadingMarker) => return Ok("heading".into()),
            Some(K::YmListMarker) => return Ok("list_item".into()),
            Some(K::YmSubtitle) => return Ok("subtitle".into()),
            Some(K::YmQuoteBlock) => return Ok("quote".into()),
            Some(K::YmAttribution) => return Ok("attribution".into()),
            Some(K::YmInlineCode) => return Ok("inline_code".into()),
            Some(K::YmEmphasisMarker) => return Ok("emph".into()),
            Some(K::YmStrongMarker) => return Ok("strong".into()),
            Some(K::YmInlineLink) => return Ok("inline_link".into()),
            Some(K::YmFenceMarker) => return Ok("code_block".into()),
            Some(K::Colon) => {
                return identifier(&node.parent().ok_or_else(|| unsupported(node))?)
                    .map(Cow::Owned);
            }
            _ => {}
        }
    }
    match green {
        Cow::Borrowed(green) => identifier_token(green, node.kind()).map(Cow::Borrowed),
        Cow::Owned(green) => {
            identifier_token(&green, node.kind()).map(|s| Cow::Owned(s.to_owned()))
        }
    }
    .ok_or_else(|| unsupported(node))
}

#[test]
fn identifier_readers_preserve_names_across_cursor_kinds() {
    use std::borrow::Cow;
    let mut builder = rowan::GreenNodeBuilder::new();
    builder.start_node(K::IdentifierExpression.into());
    builder.token(K::Identifier.into(), "名前");
    builder.finish_node();
    let node = Node::new_root(builder.finish());
    assert!(matches!(identifier_text(&node), Ok(Cow::Borrowed("名前"))));
    let editable = node.clone_for_update();
    let name = identifier_text(&editable).unwrap();
    assert!(matches!(name, Cow::Owned(_)));
    assert_eq!(name, identifier(&node).unwrap());
}

// Unlike plain_identifier, punctuation may surround the single name.
// Synthetic expression names are handled in identifier above.
fn identifier_token(green: &rowan::GreenNodeData, kind: K) -> Option<&str> {
    let mut names = green.children().filter_map(|e| e.into_token()).filter(|t| {
        t.kind() == K::Identifier.into()
            || kind == K::NullfixOperatorUse && t.kind() == K::Operator.into()
    });
    let name = names.next()?;
    names.next().is_none().then(|| name.text())
}
