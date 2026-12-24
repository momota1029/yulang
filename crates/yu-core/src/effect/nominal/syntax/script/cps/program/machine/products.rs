use super::*;
use std::collections::{BTreeMap, VecDeque};

impl<const TRACE: bool> Machine<'_, TRACE> {
    // Matching standard wrappers preserve the comparison on the
    // payload. Keep nominal members on the machine's own call stack.
    pub(super) fn comparison(&self, left: &mut V, right: &mut V) -> Option<u32> {
        loop {
            match (&*left, &*right) {
                (V::Variant(a, _), V::Variant(b, _)) if Arc::ptr_eq(&a.0, &b.0) => {
                    if let Some(cmp) = &a.0.comparison {
                        return Some(cmp.function);
                    }
                    self.p.list_comparison?;
                    (*left, *right) = (a.1.clone()?, b.1.clone()?);
                }
                (V::Struct(a, _), V::Struct(b, _)) if Arc::ptr_eq(&a.layout, &b.layout) => {
                    return a.layout.comparison;
                }
                (a, b) if a.may_call_element() && b.may_call_element() => {
                    return self.p.list_comparison;
                }
                _ => return None,
            }
        }
    }

    pub(super) fn build(&mut self, dst: u32, shape: &Product) -> Run<V> {
        match shape {
            Product::Text(args) => {
                let mut output = String::new();
                for &src in args.slice(self.p) {
                    let value = self.read(src)?;
                    let part = value.text()?;
                    output
                        .try_reserve(part.len())
                        .map_err(|_| RuntimeError::Abort("string too large".into()))?;
                    output.push_str(part);
                }
                Ok(V::pack(Value::Text(output.into())))
            }
            Product::Struct(layout, xs) => {
                let fields = xs
                    .slice(self.p)
                    .iter()
                    .map(|&x| self.read(x))
                    .collect::<Run<Vec<_>>>()?;
                let mobile = fields.iter().any(V::mobile);
                Ok(V::Struct(
                    Rc::new(value::Instance {
                        layout: self.p.layouts[*layout].clone(),
                        fields,
                    }),
                    mobile,
                ))
            }
            Product::Tuple(xs) => Ok(V::components(self.gather(*xs)?)),
            Product::Record(fields) => {
                let mut map = BTreeMap::new();
                for (label, src) in fields {
                    let v = self.read(*src)?;
                    if let Some(key) = label {
                        map.entry(key.clone()).or_insert(v);
                    } else {
                        let V::Record(r, _) = v else {
                            return Err(Invalid);
                        };
                        for (k, v) in r.iter() {
                            map.entry(k.clone()).or_insert_with(|| v.clone());
                        }
                    }
                }
                Ok(V::record(map))
            }
            Product::List(xs) => {
                if let &[(src, false)] = xs.as_slice() {
                    return Ok(V::single(self.read(src)?));
                }
                if let &[(src, true)] = xs.as_slice() {
                    return self.read(src)?.sequence();
                }
                let mut end = xs.len();
                let (mut items, mut kind) = if let Some(&(src, true)) = xs.last() {
                    end -= 1;
                    // Each evaluated subexpression has a fresh temporary
                    // above dst. Bindings below dst must remain untouched.
                    let tail = if let Src::Local(i) = src
                        && i >= dst
                    {
                        std::mem::replace(&mut self.regs[self.base + i as usize], V::Unit)
                    } else {
                        self.consume(src)?
                    };
                    tail.sequence()?.into_flat()?
                } else {
                    (VecDeque::with_capacity(end), value::Elements::Plain)
                };
                for &(src, spread) in xs[..end].iter().rev() {
                    let x = self.read(src)?;
                    if spread {
                        let seq = x.sequence()?;
                        for i in (0..seq.len()?).rev() {
                            let v = seq.at(i)?;
                            kind.add(&v, items.is_empty());
                            items.push_front(v);
                        }
                    } else {
                        kind.add(&x, items.is_empty());
                        items.push_front(x)
                    }
                }
                Ok(V::list(items, kind))
            }
        }
    }
}
