//! A reference names a live state delimiter. Its address is relative
//! to the saved register window. Registers below the cut remain shared.
use super::*;
mod text;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn cell(&self, r: Src) -> Run<usize> {
        let id = match r {
            Src::Local(i) | Src::Take(i) => match self.regs[self.base + i as usize] {
                V::Reference(id) => id,
                _ => return Err(Invalid),
            },
            _ => match self.read(r)? {
                V::Reference(id) => id,
                _ => return Err(Invalid),
            },
        };
        self.state_position(id)
    }

    pub(super) fn state_position(&self, id: usize) -> Run<usize> {
        self.marks
            .iter()
            .rev()
            .find_map(|m| match m {
                Mark::State { position, identity } if *identity == id => Some(*position),
                _ => None,
            })
            .ok_or(Invalid)
    }

    pub(super) fn store(&mut self, r: Src, x: Src, path: u32) -> Run<()> {
        let i = self.cell(r)?;
        let value = self.read(x)?;
        let steps = &self.p.updates[path as usize];
        if steps.is_empty() {
            // A scalar cell has a fixed numeric representation. For
            // a reference chosen at runtime use the selected location.
            let center = match &self.regs[i] {
                V::Float(_) => Some(Shape::Number(Base::Float)),
                V::Scalar(old) => match old.as_ref() {
                    Value::Rat(_) => Some(Shape::Number(Base::Rat)),
                    _ => None,
                },
                _ => None,
            };
            self.regs[i] = value.widen(center.as_ref())?;
            return Ok(());
        }
        // The path follows the value at the store, after RHS effects.
        // An earlier read or another branch can still own its old version.
        let root = std::mem::replace(&mut self.regs[i], V::Unit);
        self.regs[i] = self.patch(root, value, path)?;
        Ok(())
    }

    // ListCell.retire. Both operands have already been evaluated.
    // Look up the *current* cell, not the source of either operand.
    // It and its reference must survive the impending register write.
    fn list_target(&self, dst: u32) -> Option<(usize, Option<u32>)> {
        let (r, path, cast) = match self.p.code.get(self.pc..)? {
            [Instr::Store(r, Src::Local(out), path), ..] if *out == dst => (*r, *path, None),
            [
                Instr::Cast(to, Src::Take(i), ty),
                Instr::Store(r, Src::Local(out), path),
                ..,
            ] if *i == dst
                && to == out
                && *to >= dst
                && matches!(&self.p.conversions[*ty as usize], Shape::List(item) if matches!(item.as_ref(), Shape::Number(_))) =>
            {
                (*r, *path, Some(*ty))
            }
            _ => return None,
        };
        if self.debugging || !self.p.updates.get(path as usize)?.is_empty() {
            return None;
        }
        match r {
            Src::Local(i) if i < dst => (),
            Src::Up(_) if dst > 0 => (),
            Src::Global(_) => (),
            _ => return None,
        }
        let i = self.cell(r).ok()?;
        (i < self.base + dst as usize && self.regs[i].is_list()).then_some((i, cast))
    }

    pub(super) fn append_lists(&mut self, dst: u32, left: V, right: V) -> Run<()> {
        let target = self.list_target(dst);
        // RegisterCalls.dead_result. Both operands are saved. The
        // temporary at dst can itself own the prefix of a nested sum.
        // Slices and frozen resumptions still participate in Rc checks.
        self.regs.truncate(self.base + dst as usize);
        if let Some((i, _)) = target {
            self.regs[i] = V::Unit;
        }
        // Numeric list conversion is elementwise, in left to right
        // order. A previously converted prefix already has its target
        // representation. Keep the original Cast and Store on the tape.
        let (left, right) = if let Some((_, Some(id))) = target {
            let ty = &self.p.conversions[id as usize];
            (left.widen(Some(ty))?, right.widen(Some(ty))?)
        } else {
            (left, right)
        };
        if TRACE {
            self.count_append(&left, &right)?;
        }
        let result = left.append(right)?;
        if let Some((i, None)) = target {
            // A list is never a numeric widening target. Publish both
            // locations before the next dispatch, including after Store.
            self.regs[i] = result.clone();
            self.pc += 1;
        }
        self.regs.push(result);
        Ok(())
    }

    pub(super) fn patch(&self, mut root: V, value: V, path: u32) -> Run<V> {
        let steps = &self.p.updates[path as usize];
        let mut slot = &mut root;
        for (n, step) in steps.iter().enumerate() {
            slot = match step {
                PathItem::Key(name) if matches!(slot, V::Struct(..)) => {
                    let V::Struct(data, has) = slot else {
                        unreachable!()
                    };
                    let i = data.layout.field(name)?;
                    *has |= value.mobile();
                    &mut Rc::make_mut(data).fields[i]
                }
                PathItem::Key(name) => {
                    let V::Record(fields, has) = slot else {
                        return Err(Invalid);
                    };
                    *has |= value.mobile();
                    Rc::make_mut(fields).get_mut(name).ok_or(Invalid)?
                }
                PathItem::Index(src) => {
                    let p = self.read(*src)?;
                    if let V::Range(span) = p {
                        if n + 1 != steps.len() {
                            return Err(Invalid);
                        }
                        *slot = slot.splice(&span, &value)?;
                        return Ok(root);
                    }
                    let idx = slot.checked_index(&p)?;
                    let last = n + 1 == steps.len();
                    if last {
                        let word = match value {
                            V::Small(x) => Some((Base::Int, x)),
                            V::Bit(bit) => Some((Base::Bool, i64::from(bit))),
                            V::Float(bits) => Some((Base::Float, bits as i64)),
                            _ => None,
                        };
                        if let Some((Base::Int, x)) = word
                            && slot.patch_fill(&[(idx, x)])
                        {
                            return Ok(root);
                        }
                        if let Some((base, bits)) = word
                            && let Some(xs) = slot.writable_words(base)
                        {
                            *xs.get_mut(idx).ok_or(Invalid)? = bits;
                            return Ok(root);
                        }
                    }
                    // Keep the allocation for an already flat value. A
                    // suffix still needs its visible origin normalized.
                    if !matches!(slot, V::List(0, xs) if matches!(&**xs, value::Sequence::Flat(..)))
                    {
                        // A scalar store can seed a later numeric loop. Use the
                        // same representation as its first write to a lazy range.
                        if last
                            && let V::Small(x) = value
                            && let Some((batch::Source::Range(first), len)) =
                                batch::Source::from(slot)
                            && let Some(range) = IntegerRange::new(first, len)
                            && let Some(updated) = range.updated(idx, x)
                        {
                            *slot = updated;
                            return Ok(root);
                        }
                        let old = std::mem::replace(slot, V::Unit);
                        let (items, kind) = old.into_flat()?;
                        *slot = V::list(items, kind);
                    }
                    let V::List(_, xs) = slot else {
                        return Err(Invalid);
                    };
                    let value::Sequence::Flat(xs, has) = Rc::make_mut(xs) else {
                        return Err(Invalid);
                    };
                    has.invalidate(&value);
                    xs.get_mut(idx).ok_or(Invalid)?
                }
            };
        }
        *slot = value;
        Ok(root)
    }
}

/// Visible portion of a list whose consecutive values all fit in an i64.
/// The allocation limit applies only to writes, never to reads.
pub(super) struct IntegerRange {
    pub(super) first: i64,
    pub(super) len: usize,
}

impl IntegerRange {
    pub(super) fn new(first: i64, len: usize) -> Option<Self> {
        if len > 0 {
            first.checked_add(i64::try_from(len - 1).ok()?)?;
        }
        Some(Self { first, len })
    }

    pub(super) fn updated(&self, i: usize, x: i64) -> Option<V> {
        if i >= self.len || self.len > lanes::MAX_CELLS {
            return None;
        }
        // ColumnSum.range_set_eq. Construct the new owner privately;
        // existing snapshots keep the original range and its bounds.
        let mut words = Vec::new();
        words.try_reserve_exact(self.len).ok()?;
        words.extend((0..self.len).map(|j| self.first + j as i64));
        words[i] = x;
        Some(V::packed(Base::Int, words, None))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn indexed_load_preserves_aliases_bounds_and_mutation() {
        let prelude = Prelude::standard().unwrap();
        for i in [0, 2, 3, -1] {
            let src = format!(
                r"my run i =
    my $rows = [[1,2],[3,4],[5,6]]
    my old = $rows[i]
    &rows[i] = [7,8]
    (old,$rows[i])
say: run ({i})"
            );
            let p = prelude.compile_cps_program_at(src.into(), None).unwrap();
            let expected = p.observe(65536).map(|p| p.0);
            let mut report = Report::default();
            let value = execute::<false>(&p.0, 65536, &mut report, None);
            assert_eq!(value, expected);
            if (0..3).contains(&i) {
                let n = 2 * i + 1;
                assert_eq!(
                    value.unwrap(),
                    format!("([{n}, {}], [7, 8])\n", n + 1).as_bytes()
                );
                assert_eq!(report.indexed_loads, 2, "{:?}", p.0.code);
            } else {
                assert!(value.is_err());
            }
        }
    }
}
