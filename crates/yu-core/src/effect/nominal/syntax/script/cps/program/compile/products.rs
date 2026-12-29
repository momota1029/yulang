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
        let fields = self.record_fields(n, d)?;
        Ok(self.build(dst, Product::Record(fields)))
    }

    pub(super) fn record_fields(
        &mut self,
        n: &Node,
        d: usize,
    ) -> Check<Vec<(Option<Arc<str>>, Src)>> {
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
        Ok(fields)
    }

    pub(super) fn project_all(
        &mut self,
        dst: u32,
        receiver: Src,
        tail: &Node,
        d: usize,
    ) -> Check<Src> {
        // Keep the receiver below the results of every earlier selector.
        // A request in a method argument must retain that whole prefix.
        let receiver = self.place(dst, receiver);
        let mut tuple = Vec::new();
        let mut fields = Vec::new();
        for entry in product::projection_entries(tail)? {
            let args = entry.call.as_slice();
            let slot = self.top;
            let (value, n) = self.select_member(slot, receiver, &entry.site, args, d)?;
            let result = if n == args.len() {
                value
            } else {
                self.apply(slot, value, &args[n..], d)?
            };
            if let Some(label) = entry.label {
                self.fields.insert(label.clone());
                fields.push((Some(Arc::from(label)), result));
            } else {
                tuple.push(result);
            }
        }
        if tail.kind() == K::ProjectionRecordTail {
            Ok(self.build(dst, Product::Record(fields)))
        } else if tuple.is_empty() {
            self.top = dst;
            Ok(Src::Unit)
        } else {
            let args = self.args(&tuple);
            Ok(self.build(dst, Product::Tuple(args)))
        }
    }

    pub(super) fn select_member(
        &mut self,
        dst: u32,
        x: Src,
        site: &Node,
        rest: &[Node],
        d: usize,
    ) -> Check<(Src, usize)> {
        if let Some(selected) = self.selected(dst, x, site, rest, d)? {
            return Ok(selected);
        }
        match identifier(site).ok().as_deref() {
            Some(method @ ("fold" | "map")) if !rest.is_empty() => {
                self.traverse(dst, x, method, rest, d)
            }
            _ => Ok((self.field(dst, x, site)?, 0)),
        }
    }

    fn field(&mut self, dst: u32, x: Src, tail: &Node) -> Check<Src> {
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
            "show" => {
                let x = self.display_value(tail, dst, x)?;
                Ok(self.produce(dst, Instr::Format(dst, x, None)))
            }
            "say" | "print" | "println" => {
                let x = self.display_value(tail, dst, x)?;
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
