use super::{Checked, Diagnostic, K, declarations::Scope, entry, parse, tokens, unsupported};
use std::sync::{Arc, OnceLock};

/// Resolved exports, shared by every entry compiled against this module.
/// The bundled module uses exactly the same path as a supplied module.
#[derive(Clone, Default)]
pub struct Prelude {
    exports: Arc<Scope>,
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
        let root = parse(text)?;
        let mut exports = Scope::default();
        for node in root.children() {
            if !tokens(&node).any(|t| t.kind() == K::PubKw) {
                return Err(unsupported(&node));
            }
            match node.kind() {
                K::EnumDeclaration => exports.declare(&node)?,
                K::UseDeclaration => exports.import(&node)?,
                _ => return Err(unsupported(&node)),
            }
        }
        Ok(Self {
            exports: Arc::new(exports),
        })
    }

    pub fn compile(&self, text: Arc<str>) -> Result<Checked, Diagnostic> {
        entry(parse(text)?, Scope::child(self.exports.clone()))
    }
}
