use super::{
    Argument, Checked, Diagnostic, FieldError, K, declarations::Scope, entry, parse, scan_header,
    tokens, unsupported,
};
use crate::effect::field::Field;
use std::{
    hash::{DefaultHasher, Hash, Hasher},
    sync::{Arc, OnceLock},
};
use yu_syntax::{
    OperatorFixity, SourceRevision, SyntaxDependencyProvenance, SyntaxDependencySlot,
    SyntaxEnvironment, SyntaxEnvironmentKey,
};

/// Resolved exports, shared by every entry compiled against this module.
/// The bundled module uses exactly the same path as a supplied module.
#[derive(Clone, Default)]
pub struct Prelude {
    pub(super) exports: Arc<Scope>,
    syntax: Arc<SyntaxEnvironment>,
}

impl Prelude {
    pub fn standard() -> Result<&'static Self, Diagnostic> {
        static LIB: OnceLock<Prelude> = OnceLock::new();
        if let Some(module) = LIB.get() {
            return Ok(module);
        }
        let module = Self::load(include_str!("../../../../../../lib/std/prelude.yu").into())?;
        Ok(LIB.get_or_init(|| module))
    }

    /// The supported module consists of public declarations and
    /// public companion globs. An empty prelude disables implicit names.
    pub fn load(text: Arc<str>) -> Result<Self, Diagnostic> {
        let header = Arc::new(scan_header(text.clone()));
        let root = parse(text.clone(), header.clone(), Arc::default())?;
        let mut exports = Scope::default();
        let mut items = root.children();
        while let Some(node) = items.next() {
            if !tokens(&node).any(|t| t.kind() == K::PubKw) {
                return Err(unsupported(&node));
            }
            if node.kind() == K::OperatorHeader {
                let rhs = items.next().ok_or_else(|| unsupported(&node))?;
                let [module, name] = super::children(&rhs, [K::IdentifierExpression, K::PathTail])?;
                if !tokens(&node).any(|t| t.kind() == K::PrefixKw)
                    || super::identifier(&module)? != "builtin"
                    || super::identifier(&name)? != "negate"
                {
                    return Err(unsupported(&rhs));
                }
            } else {
                exports.declare(&node)?;
            }
        }
        let mut hash = DefaultHasher::new();
        text.hash(&mut hash);
        let syntax = SyntaxEnvironment::from_imported_headers(
            SyntaxEnvironmentKey::from_fingerprint(hash.finish()),
            [(
                SyntaxDependencySlot::from_index(0).unwrap(),
                header.as_ref(),
            )],
            Arc::from([SyntaxDependencyProvenance::new(
                "prelude".into(),
                SourceRevision::UNTRACKED,
            )]),
        )
        .map_err(|_| unsupported(&root))?;
        Ok(Self {
            exports: Arc::new(exports),
            syntax: Arc::new(syntax),
        })
    }

    pub(super) fn parse(&self, text: Arc<str>) -> Result<super::Node, Diagnostic> {
        let header = Arc::new(scan_header(text.clone()));
        parse(text, header, self.syntax.clone())
    }

    pub(super) fn is_negation(&self, spelling: &str) -> bool {
        self.syntax
            .operators()
            .definition(spelling)
            .is_some_and(|d| d.declaration_site(OperatorFixity::Prefix).is_some())
    }

    /// Resolve a callback field and substitute just the receiver parameters.
    pub fn field(&self, owner: &str, label: &str, args: &[Argument]) -> Result<Field, FieldError> {
        self.exports
            .structures
            .get(owner)
            .ok_or(FieldError::UnknownOwner)?
            .field(label, args)
    }

    pub fn compile(&self, text: Arc<str>) -> Result<Checked, Diagnostic> {
        entry(self.parse(text)?, Scope::child(self.exports.clone()))
    }
}

/// The host supplies one non-returning call of type str -> never.
/// Its message is part of the Yulang body, not chosen by the optimizer.
pub(super) fn abort_message(expr: &super::Node) -> Result<Arc<str>, Diagnostic> {
    use super::{children, identifier, one};
    let [module, op, arg] = children(expr, [K::IdentifierExpression, K::PathTail, K::MlArgument])?;
    if identifier(&module)? != "builtin" || identifier(&op)? != "abort" {
        return Err(unsupported(expr));
    }
    let literal = one(&one(&arg, K::OperatorChain)?, K::StringLiteral)?;
    let mut parts = tokens(&literal);
    let Some(start) = parts.next() else {
        return Err(unsupported(&literal));
    };
    let Some(text) = parts.next() else {
        return Err(unsupported(&literal));
    };
    if start.kind() != K::StringStart
        || start.text() != "\""
        || text.kind() != K::StringText
        || literal.children().next().is_some()
        || !parts.map(|t| t.kind()).eq([K::StringEnd])
    {
        return Err(unsupported(&literal));
    }
    Ok(Arc::from(text.text()))
}
