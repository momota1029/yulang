//! Evaluation order is fixed before constructing the value. In
//! particular a hidden field in a spread still evaluates its expression.
use super::*;
use crate::effect::nominal::syntax::script::product;

impl Compiler<'_> {
    pub(super) fn build(&mut self, dst: u32, shape: Product) -> Src {
        let i = self.p.products.len() as u32;
        self.p.products.push(shape);
        self.produce(dst, Instr::Build(dst, i))
    }

    pub(super) fn list(&mut self, n: &Node, d: usize) -> Check<Src> {
        let dst = self.top;
        let mut items = Vec::new();
        for item in n.children() {
            let spread = item.kind() == K::ListExpressionSpreadItem;
            let expr = if spread {
                one(&item, K::OperatorChain)?
            } else {
                item
            };
            let value = self.expr(&expr, d)?;
            items.push((value, spread));
        }
        Ok(self.build(dst, Product::List(items)))
    }

    pub(super) fn tuple(&mut self, n: &Node, d: usize) -> Check<Src> {
        if !product::comma(n) {
            return Err(unsupported(n));
        }
        let dst = self.top;
        let mut parts = Vec::new();
        for part in n.children() {
            parts.push(self.expr(&part, d)?);
        }
        let args = self.args(&parts);
        Ok(self.build(dst, Product::Tuple(args)))
    }

    pub(super) fn record(&mut self, n: &Node, d: usize) -> Check<Src> {
        let dst = self.top;
        let mut fields = Vec::new();
        for stmt in acts::statements(n) {
            let (key, expr) = product::entry(&stmt)?;
            let x = if expr.kind() == K::IdentifierExpression {
                self.read(&identifier(&expr)?, &expr)?
            } else {
                self.expr(&expr, d + 1)?
            };
            if let Some(name) = &key {
                self.fields.insert(name.clone());
            }
            fields.push((key.map(Arc::from), x));
        }
        Ok(self.build(dst, Product::Record(fields)))
    }

    pub(super) fn field(&mut self, dst: u32, x: Src, tail: &Node) -> Check<Src> {
        if let Some(i) = tokens(tail).find_map(|t| t.text().parse::<usize>().ok()) {
            return Ok(self.project(dst, x, Projection::Item(i)));
        }
        let name = identifier(tail)?;
        match name.as_str() {
            "debug" => {
                let idx = self.p.formats.len() as u32;
                self.p.formats.push(Format {
                    kind: crate::recursive::branch::format::Kind::Debug,
                    ..Default::default()
                });
                Ok(self.produce(dst, Instr::Format(dst, x, Some(idx))))
            }
            "throw" => Ok(self.produce(dst, Instr::Throw(dst, x))),
            "show" => Ok(self.produce(dst, Instr::Format(dst, x, None))),
            "say" | "print" | "println" => {
                self.emit(Instr::Write(x, name != "print"));
                self.top = dst;
                Ok(Src::Unit)
            }
            _ => {
                self.projections.push((name.clone(), tail.clone()));
                Ok(self.project(dst, x, Projection::Named(name.into())))
            }
        }
    }
}
