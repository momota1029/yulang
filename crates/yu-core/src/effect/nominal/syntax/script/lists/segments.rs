//! §4b.1, §6.5. Lists with union or any elements can have disjoint
//! physical layouts. Keep each run and its exclusive end in logical
//! element coordinates. No element is read while building the list.
use super::*;

#[derive(Clone)]
pub(in super::super) struct Segment {
    pub source: Run,
    // All runs share a projection. A finite union retains its
    // members and has no projection to any.
    pub top: Option<rows::AnyPosition>,
    // The first retained item in this source. None denotes zero.
    pub start: Option<usize>,
    pub end: usize,
}

#[derive(Clone)]
pub(in super::super) enum Run {
    List(Data),
    // A frozen handle whose elements have independent choice tags.
    Items(usize),
}

fn number(n: usize) -> Expr {
    Expr::Literal(Value::Num(n.into()))
}

pub(in super::super) fn length(parts: &[Segment]) -> Expr {
    parts
        .last()
        .map_or_else(|| number(0), |part| Expr::Read(part.end + 1))
}

impl Driver<'_> {
    pub(super) fn append_segments(
        &mut self,
        a: &Data,
        b: &Data,
        top: Option<rows::AnyPosition>,
        site: &Node,
    ) -> Check<Data> {
        let start = self.cells.len();
        let mut parts = Vec::new();
        for value in [a, b] {
            // Prefix ends are already in result coordinates. Retaining
            // their slots also identifies an uncut accumulator prefix.
            if parts.is_empty()
                && let Data::Segments(xs) = value
            {
                parts.extend(xs.iter().cloned().map(|mut part| {
                    part.top = top.clone();
                    part
                }));
                continue;
            }
            let base = length(&parts);
            let mut add = |d: &mut Self, source: Run, start: Option<usize>, size: Expr| {
                let end = d.slot(Expr::Binary(
                    Op::Add,
                    Box::new(base.clone()),
                    Box::new(size),
                ));
                parts.push(Segment {
                    source,
                    top: top.clone(),
                    start,
                    end,
                });
            };
            match value {
                Data::Segments(xs) => {
                    for part in xs.iter() {
                        add(
                            self,
                            part.source.clone(),
                            part.start,
                            Expr::Read(part.end + 1),
                        );
                    }
                }
                Data::Sequence(i) if self.known_empty(*i) => {}
                Data::List(xs) if xs.owner().is_none() => {
                    if !xs.is_empty() {
                        add(self, Run::List(value.clone()), None, number(xs.len()));
                    }
                }
                _ => {
                    let first =
                        arrays::Uses::sequence_register(value).ok_or_else(|| mismatch(site))?;
                    let size = self.list_length(first);
                    add(self, Run::List(value.clone()), None, size);
                }
            }
        }
        // Indexing emits one alternative per dynamic run or static
        // item. Bound the generated code independently of runtime length.
        let mut left = rows::TREE_LIMIT;
        for part in &parts {
            let width = match &part.source {
                Run::List(Data::List(items)) => items.len(),
                _ => 1,
            };
            left = left.checked_sub(width).ok_or_else(|| unsupported(site))?;
        }
        // §4b.1. Concatenation yields a list. The length carries
        // this requirement through a whole replacement. Give a
        // retained prefix its own end so xs + [] cannot weaken xs.
        if let Some(last) = parts.last_mut()
            && last.end < start
        {
            let end = self.push(Expr::Read(last.end + 1), Event::Private);
            last.end = self.slot(end);
        }
        let result = Data::Segments(parts.into());
        self.arrays.retain_list_view(&result);
        Ok(result)
    }

    // §3b.3. After a successful length test, intersect each run with
    // [lo, hi). Keep the sources flat, including when a tail is matched
    // again or appended. Equal ends denote empty intersections.
    pub(super) fn segment_window(&mut self, parts: &[Segment], lo: Expr, hi: Expr) -> Data {
        let min = |x: Expr, y: Expr| {
            Expr::Branch(
                Box::new(Expr::Binary(
                    Op::Less,
                    Box::new(x.clone()),
                    Box::new(y.clone()),
                )),
                Box::new(x),
                Box::new(y),
            )
        };
        let lo = Expr::Read(self.slot(lo) + 1);
        let hi = Expr::Read(self.slot(hi) + 1);
        let mut skipped = number(0);
        let mut window = Vec::with_capacity(parts.len());
        for part in parts {
            let limit = Expr::Read(part.end + 1);
            let prefix = Expr::Read(self.slot(min(lo.clone(), limit.clone())) + 1);
            let end = self.slot(Expr::Binary(
                Op::Sub,
                Box::new(min(hi.clone(), limit)),
                Box::new(prefix.clone()),
            ));
            let delta = Expr::Binary(Op::Sub, Box::new(prefix.clone()), Box::new(skipped));
            let start = self.slot(match part.start {
                None => delta,
                Some(i) => Expr::Binary(Op::Add, Box::new(Expr::Read(i + 1)), Box::new(delta)),
            });
            window.push(Segment {
                source: part.source.clone(),
                top: part.top.clone(),
                start: Some(start),
                end,
            });
            skipped = prefix;
        }
        Data::Segments(window.into())
    }

    // The bounds check reports the logical index and the total length.
    // The guard must precede every local read, including a read of an
    // empty column. Equal adjacent ends simply skip the empty run.
    pub(in super::super) fn segment_item(
        &mut self,
        parts: &[Segment],
        index: Expr,
        walk: bool,
        site: &Node,
    ) -> Check<Data> {
        let key = if walk {
            index
        } else {
            let lo = self.slot(number(0));
            let hi = self.slot(length(parts));
            let key = self.slot(index);
            self.element(ListOp::CheckedOffset { lo, hi, key }, number(0))
        };
        if let [
            Segment {
                source: Run::Items(array),
                top: Some(top),
                start: None,
                ..
            },
        ] = parts
        {
            let item = self.read_boxed_item(*array, key, site)?;
            return self.project_item(item, top, site);
        }
        let mut producers = Vec::with_capacity(parts.len());
        let mut base = number(0);
        for (i, part) in parts.iter().enumerate() {
            let end = Expr::Read(part.end + 1);
            let skip = if i + 1 == parts.len() {
                None
            } else {
                let test = Expr::Binary(Op::Greater, Box::new(end.clone()), Box::new(key.clone()));
                Some(self.unless(Data::Scalar(Base::Bool, test), site)?)
            };
            let offset = Expr::Binary(Op::Sub, Box::new(key.clone()), Box::new(base));
            let offset = match part.start {
                Some(first) => {
                    Expr::Binary(Op::Add, Box::new(Expr::Read(first + 1)), Box::new(offset))
                }
                None => offset,
            };
            let value = match &part.source {
                Run::List(value) => self.read_run(value, offset, walk, part.top.is_some(), site)?,
                Run::Items(array) => self.read_boxed_item(*array, offset, site)?,
            };
            producers.push((Some(self.steps.len()), value));
            self.steps.push(Step::Jump(usize::MAX));
            if let Some(at) = skip {
                self.patch(at);
            }
            base = end;
        }
        let Some(first) = parts.first() else {
            // The checked offset above is still evaluated.
            return Ok(Data::Never(None));
        };
        self.join_items(producers, first.top.as_ref(), site)
    }

    fn read_run(
        &mut self,
        source: &Data,
        offset: Expr,
        walk: bool,
        opaque: bool,
        site: &Node,
    ) -> Check<Data> {
        match source {
            Data::Sequence(xs) if walk => Ok(self.list_step(*xs, offset)),
            Data::Sequence(xs) => Ok(self.list_index(*xs, offset)),
            Data::Columns(xs) => {
                let local = self.slot(offset);
                xs.read(self, local, walk, site)
            }
            Data::List(xs) => self.index_items(xs, offset, site),
            Data::Segments(xs) => self.segment_item(xs, offset, true, site),
            Data::Choice(slot) => self.dispatch(*slot, site, |d, value| {
                // Length and offset checks already exclude this arm. It
                // contributes no element layout to the producer join.
                if d.empty_run(&value) {
                    return Ok(Data::Never(None));
                }
                let item = d.read_run(&value, offset.clone(), walk, opaque, site)?;
                // Dispatch can join the fields of ordinary products.
                // An explicit any projection still needs the original
                // alternatives until its path is applied by join_items.
                if !opaque && matches!(item, Data::Record(None, _) | Data::Tuple(_)) {
                    Ok(item)
                } else {
                    d.choice_value(item, site)
                }
            }),
            _ => Err(mismatch(site)),
        }
    }

    pub(in super::super) fn select_segments(
        &mut self,
        branch: usize,
        yes: Data,
        no: Data,
        site: &Node,
    ) -> Check<Data> {
        let top = self
            .decisions
            .top_lists
            .get(site)
            .or_else(|| yes.list_position())
            .or_else(|| no.list_position())
            .cloned();
        let yes = self.freeze_list(yes, top.as_ref());
        let no = self.freeze_list(no, top.as_ref());
        let source = self.choose_list(branch, yes, no, site)?;
        self.selected_list(source, top, site)
    }

    // Opening a captured list gives it a new register, losing its
    // writer. Preserve a known zero length before that relocation.
    pub(in super::super) fn freeze_list(
        &self,
        value: Data,
        top: Option<&rows::AnyPosition>,
    ) -> Data {
        match value {
            Data::Sequence(i) if self.known_empty(i) => {
                Data::List(Items::literal(Vec::new(), top.cloned()))
            }
            v => v,
        }
    }

    // An empty decoder table in a captured run cannot contribute an
    // item any more than an empty literal can. Keep the run's length
    // test for mixed selections and omit precisely its item arm.
    fn empty_run(&self, value: &Data) -> bool {
        match value {
            Data::List(xs) => xs.is_empty(),
            Data::Segments(parts) => self.vacant_runs(parts),
            _ => false,
        }
    }

    fn vacant_runs(&self, parts: &[Segment]) -> bool {
        parts
            .iter()
            .all(|p| matches!(p.source, Run::Items(i) if self.closed_vacant_items(i)))
    }

    pub(super) fn selected_list(
        &mut self,
        source: Data,
        top: Option<rows::AnyPosition>,
        site: &Node,
    ) -> Check<Data> {
        let Data::Choice(slot) = source else {
            return Err(mismatch(site));
        };
        let mut all_empty = true;
        let size = self.dispatch(slot, site, |d, value| {
            all_empty &= d.empty_run(&value);
            let len = match &value {
                Data::Segments(xs) => length(xs),
                Data::List(xs) => number(xs.len()),
                _ => {
                    let first =
                        arrays::Uses::sequence_register(&value).ok_or_else(|| mismatch(site))?;
                    d.list_length(first)
                }
            };
            Ok(Data::Scalar(Base::Int, len))
        })?;
        // If all alternatives are frozen empty runs, no element
        // can supply a packet to decode on a later traversal.
        if all_empty {
            return Ok(Data::List(Items::literal(Vec::new(), top)));
        }
        let end = self.slot(size.require(Base::Int, site)?);
        Ok(Data::Segments(Rc::new([Segment {
            source: Run::List(source),
            top,
            start: None,
            end,
        }])))
    }

    // A selected list is packed as a whole. Check its actual rows and
    // keep conversions local to the selected arm, preserving slice bounds.
    pub(in super::super) fn expect_segments(
        &mut self,
        mut parts: Rc<[Segment]>,
        ty: &Node,
        site: &Node,
        header: bool,
    ) -> Check<Data> {
        if parts.iter().any(|p| matches!(p.source, Run::Items(_))) {
            // Only the retained, selected packets are available here.
            // Check and freeze each row with the declared element type.
            let arg = self.annotation_list_argument(ty)?;
            let item = one(&arg, K::TypeExpression)?;
            // A projected table with no reachable tag cannot have
            // supplied an element. Preserve the vacant child when
            // capturing this row at its annotation.
            if self.vacant_runs(&parts) {
                return Ok(Data::List(Items::literal(Vec::new(), parts[0].top.clone())));
            }
            return self.expect_boxed_items(parts, &item, site, header);
        }
        let arg = self.annotation_list_argument(ty)?;
        let item = one(&arg, K::TypeExpression)?;
        let declared = self.stored_item_position(&item);
        for part in Rc::make_mut(&mut parts) {
            if let Some(top) = &declared {
                part.top = Some(top.clone());
            }
            let Run::List(value) = &mut part.source else {
                return Err(mismatch(site));
            };
            *value = match value {
                Data::Choice(slot) => self.dispatch(*slot, site, |d, v| {
                    let checked = d.expect_in(v, ty, site, header)?;
                    d.choice_value(checked, site)
                })?,
                _ => self.expect_in(value.clone(), ty, site, header)?,
            };
        }
        Ok(Data::Segments(parts))
    }

    pub(in super::super) fn render_segments(
        &mut self,
        source: &Data,
        site: &Node,
        mode: product::Rendering,
    ) -> Check<Expr> {
        use product::{append, text};
        let out = self.store(Base::Str, text("["));
        let sep = self.store(Base::Str, text(""));
        self.traverse(source.clone(), site, |d, value, _| {
            let prefix = append(
                out.clone().require(Base::Str, site)?,
                sep.clone().require(Base::Str, site)?,
            );
            let next = append(prefix, d.render(&value, site, mode)?);
            let next = d.store(Base::Str, next);
            d.write(&out, next, site)?;
            let comma = d.store(Base::Str, text(", "));
            d.write(&sep, comma, site)
        })?;
        Ok(append(out.require(Base::Str, site)?, text("]")))
    }
}
