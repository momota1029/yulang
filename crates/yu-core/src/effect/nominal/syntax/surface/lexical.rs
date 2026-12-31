//! The lexical subset accepted by whole-declaration splices. Projection
//! observes the original green children. A local window or a surface
//! without a saved index can also be checked with the iterative walker.
use super::{GreenNodeData, K, NodeOrToken, Surface};
use rowan::{GreenTokenData, Language};
use yu_syntax::YulangLanguage;

// The index is valid only for the checked flat grammar below. Include
// parameters and uses (even of the prelude), not just exported names.
#[derive(Debug, Default, PartialEq, Eq)]
pub(in super::super) struct Index(rustc_hash::FxHashMap<Word, usize>);

// bare_name admits only Identifier tokens. Index their exact bytes, so
// a repeated occurrence can borrow its spelling without cloning a leaf.
// Keep one parentless green token per distinct spelling.
#[derive(Debug)]
struct Word(rowan::GreenToken);

impl std::borrow::Borrow<str> for Word {
    fn borrow(&self) -> &str {
        self.0.text()
    }
}

impl std::hash::Hash for Word {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.text().hash(state);
    }
}

impl PartialEq for Word {
    fn eq(&self, other: &Self) -> bool {
        self.0.text() == other.0.text()
    }
}
impl Eq for Word {}

impl Index {
    pub(in super::super) fn absent(&self, name: &GreenTokenData) -> bool {
        !matches!(name.text(), "my" | "our") && !self.0.contains_key(name.text())
    }

    pub(in super::super) fn add(&mut self, name: &GreenTokenData, hint: usize) {
        if self.0.is_empty() {
            self.0.reserve(hint);
        }
        if let Some(count) = self.0.get_mut(name.text()) {
            *count += 1;
        } else {
            self.0.insert(Word(name.to_owned()), 1);
        }
    }

    pub(in super::super) fn remove(&mut self, name: &GreenTokenData) {
        let n = self.0.get_mut(name.text()).expect("indexed identifier");
        *n -= 1;
        if *n == 0 {
            self.0.remove(name.text());
        }
    }
}

pub(super) enum Part<'a> {
    Branch,
    Name(&'a GreenTokenData),
    Plain(&'a GreenTokenData),
    Other,
}

// The root alternates statements and LF. An unrecognized part, including
// a malformed name, resumes ordinary projection right at this child.
pub(super) fn classify<'a>(
    root: &GreenNodeData,
    frame: &super::Frame<'_>,
    child: NodeOrToken<&'a GreenNodeData, &'a GreenTokenData>,
) -> Part<'a> {
    if std::ptr::eq(root, frame.node) {
        let i = root.children().len() - frame.rest.len() - 1;
        return match child {
            NodeOrToken::Node(n) if statement(i, n) => Part::Branch,
            NodeOrToken::Token(t) if separator(i, t) => Part::Plain(t),
            _ => Part::Other,
        };
    }
    match child {
        // Spaces, decimal digits, delimiters, '=' and my/our keywords
        // have no projection, loading, control or diagnostic effects.
        NodeOrToken::Token(t) if simple_token(t) => Part::Plain(t),
        NodeOrToken::Token(_) => Part::Other,
        NodeOrToken::Node(n) => match YulangLanguage::kind_from_raw(n.kind()) {
            // The ordinary projection must see this pattern to request the
            // §3b.5 check. Taking only its token would skip that request.
            K::IdentifierPattern
                if bare_name(n).is_some_and(|word| super::tested_name(word.text())) =>
            {
                Part::Other
            }
            K::IdentifierPattern | K::IdentifierExpression => {
                bare_name(n).map_or(Part::Other, Part::Name)
            }
            k if nested(k) => Part::Branch,
            _ => Part::Other,
        },
    }
}

pub(in super::super) fn eligible(s: &Surface) -> bool {
    !(s.sites.infixes.active()
        || s.sites.infixes.has_imports()
        || !s.sites.embeds.is_empty()
        || !s.sites.anchors.is_empty()
        || !s.sites.local_libraries.is_empty()
        || !s.sites.programs.is_empty()
        || s.sites.control_names
        || s.sites.needs_pattern_checks
        || s.sites.parser_actions
        || s.handlers
        || s.flow
        || s.args
        || s.float_rows
        || s.hdf5
        || s.read_stream
        || s.time
        || s.files
        || s.net
        || s.config
        || s.testing
        || s.math
        || s.math_type)
}

pub(in super::super) fn statement(i: usize, n: &GreenNodeData) -> bool {
    i % 2 == 0 && (n.kind() == K::BindingStatement.into() || n.kind() == K::OperatorChain.into())
}

pub(in super::super) fn separator(i: usize, t: &GreenTokenData) -> bool {
    i % 2 == 1 && t.kind() == K::Newline.into() && t.text() == "\n"
}

pub(in super::super) fn nested(kind: K) -> bool {
    matches!(
        kind,
        K::BindingStatement
            | K::BindingHeader
            | K::BindingBody
            | K::Pattern
            | K::PatternMlApplicationTail
            | K::PatternCallTail
            | K::OperatorChain
            | K::MlArgument
            | K::IntegerLiteral
            | K::ParenthesizedExpression
            | K::CallTail
            | K::ColonApplicationTail
    )
}

pub(in super::super) fn bare_name(part: &GreenNodeData) -> Option<&GreenTokenData> {
    let mut children = part.children();
    let token = children.next()?.into_token()?;
    (children.next().is_none() && token.kind() == K::Identifier.into() && !token.text().is_empty())
        .then_some(token)
}

pub(in super::super) fn simple_token(token: &GreenTokenData) -> bool {
    match YulangLanguage::kind_from_raw(token.kind()) {
        K::MyKw | K::OurKw | K::Equals | K::LParen | K::RParen | K::Comma => true,
        K::Integer => token.text().bytes().all(|c| c.is_ascii_digit()),
        K::Whitespace => token.text().bytes().all(|c| c == b' '),
        _ => false,
    }
}
