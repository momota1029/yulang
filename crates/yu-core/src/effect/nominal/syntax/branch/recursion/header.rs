//! A closed unary function can carry scalar constraints. Structural,
//! higher-order, and effectful signatures need the script elaborator.
use super::super::super::{children, declarations, script};
use super::*;

#[derive(Clone, PartialEq)]
pub(super) struct Parameter {
    pub name: String,
    pub input: Option<Union>,
    pub output: Option<Union>,
}

impl Parameter {
    pub(super) fn annotated(&self) -> bool {
        self.input.is_some() || self.output.is_some()
    }
}

impl Prelude {
    pub(super) fn recursive_binding(
        &self,
        item: &Node,
        types: &declarations::Scope,
    ) -> Result<(String, Option<Parameter>, Node), Diagnostic> {
        let (name, mut parts, rhs) = self.binding_parts(item, &self.exports)?;
        let Some(tail) = parts.next() else {
            return Ok((name, None, rhs));
        };
        if !matches!(
            tail.kind(),
            K::PatternMlApplicationTail | K::PatternCallTail
        ) {
            return Err(unsupported(&tail));
        }
        let pat =
            script::parameter_pattern(one(&tail, K::Pattern)?).ok_or_else(|| unsupported(&tail))?;
        let (id, input) = if pat
            .last_child()
            .is_some_and(|n| n.kind() == K::PatternTypeAnnotation)
        {
            let [id, annotation] =
                children(&pat, [K::IdentifierPattern, K::PatternTypeAnnotation])?;
            (id, Some(scalar(types, &annotation)?))
        } else {
            (one(&pat, K::IdentifierPattern)?, None)
        };
        let param = self.exports.argument_name(&id)?.unwrap_or_default();
        let output = parts.next().map(|n| scalar(types, &n)).transpose()?;
        if let Some(extra) = parts.next() {
            return Err(unsupported(&extra));
        }
        Ok((
            name,
            Some(Parameter {
                name: param,
                input,
                output,
            }),
            rhs,
        ))
    }
}

fn scalar(types: &declarations::Scope, node: &Node) -> Result<Union, Diagnostic> {
    if node.kind() == K::PatternTypeAnnotation
        && let Annotation::Scalar(ty) = Annotation::read(types, node)?
        && ty.sole_atom().is_some()
        && ty.downward() == ty
    {
        return Ok(ty);
    }
    Err(unsupported(node))
}
