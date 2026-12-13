//! List expressions share a reader between schemes and executable code.
use super::{
    Cause, Diagnostic, K, Node, Prelude, error, expressions::strip, identifier, one, tokens,
    unsupported,
};
use crate::{
    interval::list::{
        Builder, Element,
        program::{Atom, Template},
    },
    mono::Value,
};
use std::{ops::Range, sync::Arc};

mod file;

impl Prelude {
    /// Read a literal. Binding this template explicitly instantiates [].
    pub fn list_literal(&self, text: Arc<str>) -> Result<Builder<String>, Diagnostic> {
        let root = self.parse(text)?;
        Ok(self.elements(&one(&root, K::OperatorChain)?, None)?.builder)
    }

    /// Infer a single unary definition such as `my f x = [1, x]`.
    pub fn list_builder(&self, text: Arc<str>) -> Result<Builder<String>, Diagnostic> {
        let root = self.parse(text)?;
        let binding = one(&root, K::BindingStatement)?;
        let (_, param, body) = self.binding(&binding)?;
        let param = param.ok_or_else(|| error(&binding, Cause::Arity))?;
        Ok(self.elements(&body, Some(&param))?.builder)
    }

    fn elements(&self, body: &Node, param: Option<&str>) -> Result<Parsed, Diagnostic> {
        let list = one(&strip(body)?, K::ListExpression)?;
        let mut items = Vec::new();
        let mut values = Vec::new();
        for item in list.children() {
            if item.kind() != K::OperatorChain {
                return Err(unsupported(&item));
            }
            let value = self.operand(&strip(&item)?, param)?;
            items.push(Element {
                site: span(&item),
                source: value.source().map(str::to_owned),
            });
            values.push(value);
        }
        Ok(Parsed {
            builder: Builder::new(span(&list), items),
            values,
        })
    }

    fn operand(&self, expr: &Node, param: Option<&str>) -> Result<Operand, Diagnostic> {
        if let Some(v) = self.literal(expr)? {
            Ok(Operand::Constant(match v {
                Value::Num(n) => Atom::Num(n),
                Value::Bit(b) => Atom::Bit(b),
            }))
        } else if let Ok(id) = one(expr, K::IdentifierExpression) {
            let name = identifier(&id)?;
            if Some(name.as_str()) != param {
                return Err(error(&id, Cause::Unknown(name)));
            }
            Ok(Operand::Input)
        } else if let Ok(f) = one(expr, K::FloatLiteral) {
            let tok = tokens(&f).next().ok_or_else(|| unsupported(&f))?;
            let value = tok
                .text()
                .replace('_', "")
                .parse::<f64>()
                .map_err(|_| unsupported(&f))?;
            if !value.is_finite() {
                return Err(error(&f, Cause::FloatRange));
            }
            Ok(Operand::Constant(Atom::Float(value)))
        } else if let Ok(s) = one(expr, K::StringLiteral) {
            if s.children().any(|x| x.kind() == K::StringInterpolation) {
                return Err(unsupported(&s));
            }
            Ok(Operand::Text(s))
        } else {
            Err(unsupported(expr))
        }
    }
}

struct Parsed {
    builder: Builder<String>,
    values: Vec<Operand>,
}

impl Parsed {
    fn template(self) -> Result<Arc<Template>, Diagnostic> {
        let values = self
            .values
            .into_iter()
            .map(Operand::resolve)
            .collect::<Result<_, _>>()?;
        Ok(Arc::new(Template {
            builder: self.builder,
            values,
        }))
    }
}

enum Operand {
    Constant(Atom),
    Text(Node),
    Input,
}

impl Operand {
    fn source(&self) -> Option<&'static str> {
        match self {
            Self::Constant(a) => Some(a.source()),
            Self::Text(_) => Some("str"),
            Self::Input => None,
        }
    }

    fn resolve(self) -> Result<Option<Arc<Atom>>, Diagnostic> {
        Ok(Some(Arc::new(match self {
            Self::Input => return Ok(None),
            Self::Constant(a) => a,
            Self::Text(s) => {
                let mut text = String::new();
                for tok in tokens(&s) {
                    match tok.kind() {
                        K::StringStart | K::StringEnd if tok.text() == "\"" => {}
                        K::StringText => text.push_str(tok.text()),
                        _ => return Err(unsupported(&s)),
                    }
                }
                Atom::Text(text.into())
            }
        })))
    }
}

fn span(node: &Node) -> Range<usize> {
    let r = node.text_range();
    usize::from(r.start())..usize::from(r.end())
}
