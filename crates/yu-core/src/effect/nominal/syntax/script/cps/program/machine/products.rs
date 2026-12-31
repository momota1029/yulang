use super::*;
use std::collections::{BTreeMap, VecDeque};

impl<const TRACE: bool> Machine<'_, TRACE> {
    // Matching standard wrappers preserve the comparison on the
    // payload. Keep nominal members on the machine's own call stack.
    pub(super) fn comparison(&self, left: &mut V, right: &mut V) -> Option<u32> {
        loop {
            match (&*left, &*right) {
                (a, b)
                    if let (Some(x), Some(y)) = (a.variant_tag(), b.variant_tag())
                        && Arc::ptr_eq(x, y) =>
                {
                    if let Some(cmp) = &x.comparison {
                        return Some(cmp.function);
                    }
                    // A tuple cannot select a list method. Leave
                    // both inputs intact for structural equality.
                    if a.plain_fields().is_some() && b.plain_fields().is_some() {
                        return None;
                    }
                    self.p.list_comparison?;
                    (*left, *right) = (a.variant_payload()?, b.variant_payload()?);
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

    pub(super) fn structure(&self, layout: usize, fields: Vec<V>) -> V {
        let mobile = fields.iter().any(V::mobile);
        V::Struct(
            Rc::new(value::Instance {
                layout: self.p.layouts[layout].clone(),
                fields,
            }),
            mobile,
        )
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
                Ok(self.structure(*layout, fields))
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
            // EmptyList.read. A map allocates its private buffer on demand.
            Product::List(xs) if xs.is_empty() => Ok(V::Empty),
            Product::List(xs) => {
                if let &[(src, false)] = xs.as_slice() {
                    // Read the item first: it may itself keep the left
                    // input alive. A sole owner can append it directly
                    // instead of allocating and immediately opening [item].
                    let item = self.read(src)?;
                    if !self.debugging
                        && let Some(&Instr::Binary(
                            target,
                            Arithmetic::Add,
                            Src::Take(left),
                            Src::Local(right) | Src::Take(right),
                        )) = self.p.code.get(self.pc)
                        && target == dst
                        && right == dst
                        && left < dst
                        && let slot = &mut self.regs[self.base + left as usize]
                        && let V::List(skip, seq) = slot
                        && let Some(value::Sequence::Flat(items, kind)) = Rc::get_mut(seq)
                        && (*skip as usize) < items.len()
                    {
                        // PushOne.visible. An empty view still returns
                        // the right singleton with its own element kind.
                        if *skip != 0 {
                            items.drain(..*skip as usize);
                            *skip = 0;
                        }
                        kind.add(&item, false);
                        items.push_back(item);
                        self.pc += 1;
                        if TRACE {
                            self.report.reused_lists += 1;
                        }
                        return Ok(std::mem::replace(slot, V::Unit));
                    }
                    return Ok(V::single(item));
                }
                if let &[(src, true)] = xs.as_slice() {
                    return self.read(src)?.sequence();
                }
                if let Some(i) = xs.iter().rposition(|&(_, spread)| spread)
                    && let Some(mut list) = self.take_spread(xs[i].0, dst)
                {
                    // Keep the private owner as well as the deque.
                    let V::List(skip, seq) = &mut list else {
                        unreachable!()
                    };
                    let Some(value::Sequence::Flat(items, kind)) = Rc::get_mut(seq) else {
                        unreachable!()
                    };
                    items.drain(..*skip as usize);
                    *skip = 0;
                    let suffix = &xs[i + 1..];
                    // Expressions have already run. Read the singles
                    // right to left, then restore their source order
                    // in the private result (LastSpread.assemble).
                    let start = items.len();
                    for &(x, _) in suffix.iter().rev() {
                        let v = self.read(x)?;
                        kind.add(&v, items.is_empty());
                        items.push_back(v);
                    }
                    for j in 0..suffix.len() / 2 {
                        items.swap(start + j, items.len() - 1 - j);
                    }
                    self.prepend(&xs[..i], items, kind)?;
                    return Ok(list);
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
                self.prepend(&xs[..end], &mut items, &mut kind)?;
                Ok(V::list(items, kind))
            }
        }
    }

    // A spread in the middle can move only on its last use or
    // from a fresh temporary. Keep the old path for shared lists,
    // other representations and queues of resumptions.
    fn take_spread(&mut self, src: Src, dst: u32) -> Option<V> {
        let i = match src {
            Src::Take(i) => i,
            Src::Local(i) if i >= dst => i,
            _ => return None,
        };
        let slot = &mut self.regs[self.base + i as usize];
        if !slot.mobile()
            && let V::List(_, xs) = slot
            && let Some(value::Sequence::Flat(..)) = Rc::get_mut(xs)
        {
            Some(std::mem::replace(slot, V::Unit))
        } else {
            None
        }
    }

    fn prepend(
        &self,
        xs: &[(Src, bool)],
        items: &mut VecDeque<V>,
        kind: &mut value::Elements,
    ) -> Run<()> {
        for &(src, spread) in xs.iter().rev() {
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
        Ok(())
    }
}
