//! Read one plain list literal or a unary definition returning one.
//! Source spans are retained even when inferred types coincide.
use super::{
    Cause, Diagnostic, K, Node, Prelude, error, expressions::strip, identifier, one, tokens,
    unsupported,
};
use crate::{
    interval::list::{Builder, Element},
    mono::Value,
};
use std::{ops::Range, sync::Arc};

impl Prelude {
    /// Type a standalone list expression (one computed binding).
    pub fn list_literal(&self, text: Arc<str>) -> Result<Builder<String>, Diagnostic> {
        let root = self.parse(text)?;
        self.elements(&one(&root, K::OperatorChain)?, None)
    }

    /// Infer a single unary definition such as `my f x = [1, x]`.
    pub fn list_builder(&self, text: Arc<str>) -> Result<Builder<String>, Diagnostic> {
        let root = self.parse(text)?;
        let binding = one(&root, K::BindingStatement)?;
        let (_, param, body) = self.binding(&binding)?;
        let param = param.ok_or_else(|| error(&binding, Cause::Arity))?;
        self.elements(&body, Some(&param))
    }

    fn elements(&self, body: &Node, param: Option<&str>) -> Result<Builder<String>, Diagnostic> {
        let list = one(&strip(body)?, K::ListExpression)?;
        let mut items = Vec::new();
        for item in list.children() {
            if item.kind() != K::OperatorChain {
                return Err(unsupported(&item));
            }
            let expr = strip(&item)?;
            let source = if let Some(v) = self.literal(&expr)? {
                Some(
                    match v {
                        Value::Num(_) => "int",
                        Value::Bit(_) => "bool",
                    }
                    .to_owned(),
                )
            } else if let Ok(id) = one(&expr, K::IdentifierExpression) {
                let name = identifier(&id)?;
                if Some(name.as_str()) != param {
                    return Err(error(&id, Cause::Unknown(name)));
                }
                None
            } else if let Ok(f) = one(&expr, K::FloatLiteral) {
                let tok = tokens(&f).next().ok_or_else(|| unsupported(&f))?;
                let value = tok
                    .text()
                    .replace('_', "")
                    .parse::<f64>()
                    .map_err(|_| unsupported(&f))?;
                if !value.is_finite() {
                    return Err(error(&f, Cause::FloatRange));
                }
                Some("float".into())
            } else if let Ok(s) = one(&expr, K::StringLiteral) {
                if s.children().any(|x| x.kind() == K::StringInterpolation) {
                    return Err(unsupported(&s));
                }
                // No interpolation means that the result type is known.
                // Building a string value belongs to code generation.
                Some("str".into())
            } else {
                return Err(unsupported(&item));
            };
            items.push(Element {
                site: span(&item),
                source,
            });
        }
        Ok(Builder::new(span(&list), items))
    }
}

fn span(node: &Node) -> Range<usize> {
    let r = node.text_range();
    usize::from(r.start())..usize::from(r.end())
}
