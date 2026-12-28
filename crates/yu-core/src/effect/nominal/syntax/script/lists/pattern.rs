//! §3b.3. Read the same sequence of projections for inference and
//! execution. Length and item coverage share the same widths.
use super::super::super::branch::decision::pattern::{Atom, alternatives_with_sites, ungroup};
use super::*;
use crate::recursive::branch::lists::RowWindow;

pub(in super::super) fn uses_list(block: &Node) -> bool {
    block
        .children()
        .filter(|n| n.kind() == K::CaseArm)
        .filter_map(|arm| arm.first_child())
        .any(|pat| root_list(&pat).is_some())
}

// Transparent grouping does not change which value the list pattern
// scrutinizes. Do not descend through a tuple or a field projection.
pub(in super::super) fn root_list(pat: &Node) -> Option<Node> {
    let mut pending = vec![pat.clone()];
    while let Some(pat) = pending.pop() {
        let Some(head) = pat.first_child() else {
            continue;
        };
        if head.kind() == K::ListPattern {
            return Some(pat);
        }
        if let Some(tail) = head
            .next_sibling()
            .filter(|n| n.kind() == K::PatternAlternationTail)
            && let Ok(right) = one(&tail, K::Pattern)
        {
            pending.push(right);
        }
        if head.kind() == K::ParenthesizedPattern
            && !product::comma(&head)
            && let Ok(inner) = one(&head, K::Pattern)
        {
            pending.push(inner);
        }
    }
    None
}

// A nested list is scrutinized only after its enclosing projection
// succeeds. In a record, match_product checks presence or evaluates
// the default before projecting a field's list (CasePatterns.field).
pub(in super::super) fn projected_list(pat: &Node) -> bool {
    if !pat
        .first_child()
        .is_some_and(|n| n.kind() == K::ListPattern)
    {
        return false;
    }
    for node in pat.ancestors().skip(1) {
        match node.kind() {
            K::Pattern => (),
            K::ParenthesizedPattern if !product::comma(&node) => (),
            K::ListPattern
            | K::ListPatternSpreadItem
            | K::RecordPatternField
            | K::PatternCallTail
            | K::PatternMlApplicationTail => return true,
            _ => return false,
        }
    }
    false
}

pub(in super::super) struct Plan {
    front: usize,
    back: usize,
    spread: bool,
    pub parts: Vec<(Projection, Node)>,
    pub aliases: Vec<(String, Node)>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(in super::super) enum Projection {
    Front(usize),
    Rest,
    Half(bool),
    Back(usize),
    Whole,
}

impl Plan {
    // §3b.6. Keep the alternatives in source order. A bare binder in a
    // list choice covers every length and uses the original subject.
    pub fn choices(d: &Driver<'_>, pat: &Node) -> Check<Vec<Self>> {
        if root_list(pat).is_none() {
            return Self::read(pat).map(|p| vec![p]);
        }
        let choices = alternatives_with_sites(pat).map_err(|_| unsupported(pat))?;
        if choices.len() == 1 {
            return Self::read(pat).map(|p| vec![p]);
        }
        choices
            .into_iter()
            .map(|(head, mut aliases)| {
                aliases.sort_by_key(|(_, site)| site.text_range().start());
                if head.kind() == K::ListPattern {
                    Self::from_list(&head, aliases)
                } else if let (Ok(Atom::Bind(name)), Ok(Atom::Bind(runtime))) = (
                    Atom::read(d.types_at(&head), &head),
                    Atom::read(&d.lib.exports, &head),
                ) && name == runtime
                {
                    if !name.is_empty() {
                        aliases.insert(0, (name, head));
                    }
                    Ok(Self {
                        front: 0,
                        back: 0,
                        spread: true,
                        parts: Vec::new(),
                        aliases,
                    })
                } else {
                    Err(mismatch(&head))
                }
            })
            .collect()
    }

    // A sole whole-value binder needs no length test. Cumulative
    // coverage, a rest binder, and alternative aliases do not imply this.
    pub fn whole_binder(&self, d: &Driver<'_>) -> bool {
        let [(Projection::Whole, node)] = self.parts.as_slice() else {
            return false;
        };
        let Ok(head) = one(&ungroup(node), K::IdentifierPattern) else {
            return false;
        };
        self.aliases.is_empty()
            && matches!((Atom::read(d.types_at(&head), &head), Atom::read(&d.lib.exports, &head)),
                (Ok(Atom::Bind(source)), Ok(Atom::Bind(runtime))) if source == runtime)
    }

    pub fn read(pat: &Node) -> Check<Self> {
        Self::read_with_aliases(pat, true)
    }

    fn read_with_aliases(pat: &Node, ordinary: bool) -> Check<Self> {
        let mut aliases = Vec::new();
        let head = if ordinary && let Some(inner) = root_list(pat) {
            for group in inner.ancestors() {
                if group.kind() == K::Pattern {
                    for alias in group.children().skip(1) {
                        if alias.kind() != K::PatternAliasTail {
                            return Err(unsupported(pat));
                        }
                        let name = identifier(&alias)?;
                        if name != "_" {
                            aliases.push((name, alias));
                        }
                    }
                }
                if &group == pat {
                    break;
                }
            }
            inner.first_child().ok_or_else(|| unsupported(&inner))?
        } else {
            single(pat)?
        };
        if head.kind() != K::ListPattern {
            if head.kind() != K::IdentifierPattern {
                return Err(mismatch(pat));
            }
            return Ok(Self {
                front: 0,
                back: 0,
                spread: true,
                parts: vec![(Projection::Whole, pat.clone())],
                aliases,
            });
        }
        Self::from_list(&head, aliases)
    }

    fn from_list(head: &Node, aliases: Vec<(String, Node)>) -> Check<Self> {
        let mut parts = Vec::new();
        let mut spread = None;
        for item in head.children() {
            match item.kind() {
                K::Pattern => parts.push((Projection::Front(parts.len()), item)),
                K::ListPatternSpreadItem => {
                    if spread.is_some() {
                        return Err(error(&item, Cause::Arity));
                    }
                    spread = Some(parts.len());
                    if let Some(rhs) = item.first_child()
                        && !one(&rhs, K::IdentifierPattern)
                            .and_then(|n| identifier(&n))
                            .is_ok_and(|x| x == "_")
                    {
                        parts.push((Projection::Rest, rhs));
                    }
                }
                _ => return Err(unsupported(&item)),
            }
        }
        let front = spread.unwrap_or(parts.len());
        let mut back = 0;
        for (part, _) in parts[front..].iter_mut().rev() {
            if matches!(part, Projection::Front(_)) {
                back += 1;
                *part = Projection::Back(back);
            }
        }
        Ok(Self {
            front,
            back,
            spread: spread.is_some(),
            parts,
            aliases,
        })
    }

    // A list view is a delayed tag test. Keep the payload projections
    // behind the length guard, notably index 0 when the list is empty.
    pub fn view(d: &Driver<'_>, pat: &Node) -> Check<Self> {
        let Some(constructor) = d.nested_constructor(pat)? else {
            return Self::read_with_aliases(pat, false);
        };
        let Tag::Enum(key) = constructor.tag else {
            return Err(mismatch(pat));
        };
        if Some(key.owner) != d.types.owner(VIEW) {
            return Err(error(pat, Cause::WrongEnum));
        }
        let mut plan = Self::view_shape(key.tag);
        plan.parts = plan
            .projections()
            .iter()
            .copied()
            .zip(constructor.payload)
            .collect();
        plan.aliases = constructor.aliases;
        Ok(plan)
    }

    fn view_shape(tag: usize) -> Self {
        Self {
            front: tag,
            back: 0,
            spread: tag == 2,
            parts: vec![],
            aliases: vec![],
        }
    }

    fn projections(&self) -> &'static [Projection] {
        match self.front {
            0 => &[],
            1 => &[Projection::Front(0)],
            _ => &[Projection::Half(false), Projection::Half(true)],
        }
    }

    pub fn width(&self) -> (usize, bool) {
        (self.front + self.back, self.spread)
    }

    pub fn fits(&self, len: usize) -> bool {
        let width = self.front + self.back;
        len == width || (self.spread && len > width)
    }

    pub fn length(&self, d: &mut Driver<'_>, value: &Data, site: &Node) -> Check<Expr> {
        let src = match value {
            Data::List(xs) => return Ok(Expr::Literal(Value::Num(xs.len().into()))),
            Data::Packed(xs) => return Ok(xs.len()),
            Data::Segments(xs) => return Ok(segments_length(xs)),
            Data::Sequence(i) => *i,
            Data::Columns(cols) => cols[0],
            _ => return Err(mismatch(site)),
        };
        Ok(d.list_length(src))
    }

    pub fn test(&self, size: Expr) -> Data {
        let width = Expr::Literal(Value::Num((self.front + self.back).into()));
        let compare = Expr::Binary(
            if self.spread { Op::Less } else { Op::Eq },
            Box::new(size),
            Box::new(width),
        );
        let test = if self.spread {
            Expr::Branch(
                Box::new(compare),
                Box::new(Expr::Literal(Value::Bit(false))),
                Box::new(Expr::Literal(Value::Bit(true))),
            )
        } else {
            compare
        };
        Data::Scalar(Base::Bool, test)
    }

    pub fn select(
        &self,
        d: &mut Driver<'_>,
        value: &Data,
        position: &Projection,
        size: &Expr,
        site: &Node,
    ) -> Check<Data> {
        if let Data::Packed(xs) = value {
            return match position {
                Projection::Whole => Ok(value.clone()),
                Projection::Front(i) => d.packed_item(xs, xs.front(*i), site),
                Projection::Back(i) => d.packed_item(xs, xs.back(*i), site),
                Projection::Half(right) => {
                    let op = ListOp::Midpoint {
                        lo: xs.lo,
                        hi: xs.hi,
                    };
                    let mid = d.element(op, Expr::Literal(Value::Num(0.into())));
                    let mid = d.slot(mid);
                    Ok(Data::Packed(Rc::new(Packed {
                        lo: if *right { mid } else { xs.lo },
                        hi: if *right { xs.hi } else { mid },
                        ..(**xs).clone()
                    })))
                }
                Projection::Rest => Ok(xs.trim(d, self.front, self.back)),
            };
        }
        if let Data::List(xs) = value {
            // The caller has already proved the length test. In
            // particular, no index is read in a skipped arm.
            return Ok(match position {
                Projection::Whole => value.clone(),
                Projection::Front(i) => xs[*i].clone(),
                Projection::Back(i) => xs[xs.len() - i].clone(),
                Projection::Half(right) => {
                    let mid = xs.len() / 2;
                    Data::List(if *right {
                        xs.trim(mid, 0)
                    } else {
                        xs.trim(0, xs.len() - mid)
                    })
                }
                Projection::Rest => Data::List(xs.trim(self.front, self.back)),
            });
        }
        let index = match position {
            Projection::Whole => return Ok(value.clone()),
            Projection::Rest | Projection::Half(_) => {
                if let Data::Segments(xs) = value {
                    let number = |i: usize| Expr::Literal(Value::Num(i.into()));
                    let (lo, hi) = if let Projection::Half(right) = position {
                        let lo = d.slot(number(0));
                        let hi = d.slot(size.clone());
                        let mid = d.element(ListOp::Midpoint { lo, hi }, number(0));
                        if *right {
                            (mid, size.clone())
                        } else {
                            (number(0), mid)
                        }
                    } else {
                        (
                            number(self.front),
                            Expr::Binary(
                                Op::Sub,
                                Box::new(size.clone()),
                                Box::new(number(self.back)),
                            ),
                        )
                    };
                    return Ok(d.segment_window(xs, lo, hi));
                }
                let mut trim = |source: usize| {
                    let op = if let Projection::Half(right) = position {
                        ListOp::Half {
                            source,
                            right: *right,
                        }
                    } else {
                        ListOp::Trim {
                            source,
                            front: self.front,
                            back: self.back,
                        }
                    };
                    let to = d.emit_list(op, Expr::Read(source + 1));
                    d.list_links.push((source, to));
                    to
                };
                return match value {
                    Data::Sequence(i) => Ok(Data::Sequence(trim(*i))),
                    Data::Columns(cols) => {
                        let window = if let Projection::Half(right) = position {
                            RowWindow::Half(*right)
                        } else {
                            RowWindow::Trim(self.front, self.back)
                        };
                        Ok(cols.window(d, window))
                    }
                    _ => Err(unsupported(site)),
                };
            }
            Projection::Front(i) => Expr::Literal(Value::Num((*i).into())),
            Projection::Back(i) => Expr::Binary(
                Op::Sub,
                Box::new(size.clone()),
                Box::new(Expr::Literal(Value::Num((*i).into()))),
            ),
        };
        match value {
            Data::Segments(xs) => d.segment_item(xs, index, true, site),
            Data::Sequence(i) => Ok(d.list_index(*i, index)),
            Data::Columns(cols) => {
                let key = d.slot(index);
                cols.read(d, key, false, site)
            }
            _ => Err(mismatch(site)),
        }
    }
}

impl Driver<'_> {
    // Materialize the selected constructor only for observation. Ordinary
    // cases compile the user's arms once, including a shared fallback.
    pub(in super::super) fn render_view(
        &mut self,
        xs: &Data,
        site: &Node,
        mode: product::Rendering,
        parents: &mut Vec<String>,
        track: bool,
    ) -> Check<(Expr, Option<Expr>)> {
        let owner = self.types.owner(VIEW).ok_or_else(|| mismatch(site))?;
        let mut exits = Vec::new();
        let len = Plan::view_shape(0).length(self, xs, site)?;
        for tag in 0..=2 {
            let plan = Plan::view_shape(tag);
            if let Data::List(items) = xs
                && !plan.fits(items.len())
            {
                continue;
            }
            let gate = if !matches!(xs, Data::List(_)) && tag != 2 {
                Some(self.unless(plan.test(len.clone()), site)?)
            } else {
                None
            };
            let mut args = plan
                .projections()
                .iter()
                .map(|pos| plan.select(self, xs, pos, &len, site))
                .collect::<Check<Vec<_>>>()?;
            let payload = match args.len() {
                0 => None,
                1 => args.pop(),
                _ => Some(Data::Tuple(args.into())),
            };
            let key = crate::effect::nominal::Key { owner, tag };
            let value = Data::Symbol(Tag::Enum(key), payload.map(Rc::new));
            let shown = self.render_constructor(&value, site, mode, parents, track)?;
            let mut result = self.store_constructor_rendering(shown);
            if let Some(branch) = gate {
                exits.push((branch, self.steps.len(), result));
                self.steps.push(Step::Jump(usize::MAX));
                self.patch(branch);
            } else {
                for (branch, exit, value) in exits.into_iter().rev() {
                    self.patch(exit);
                    result = self.merge(branch, value, result, site)?;
                }
                return Self::read_constructor_rendering(result, track, site);
            }
        }
        Err(mismatch(site))
    }
}

// Keep the common whole-length proof cheap. Only build the joint
// length and element matrix if unguarded binders left a gap.
#[derive(Default)]
pub(in super::super) struct Coverage {
    pub lengths: LengthSet,
    // A length mismatch at specialization skips all item projections.
    // In that case we have no evidence about record presence.
    partial: Vec<(Plan, Option<patterns::Optional>)>,
}

impl Coverage {
    pub fn add(
        &mut self,
        plan: Plan,
        irrefutable_items: bool,
        optional: Option<&patterns::Optional>,
    ) {
        if irrefutable_items {
            self.lengths.add(&plan);
        } else {
            self.partial.push((plan, optional.cloned()));
        }
    }

    pub fn full(
        &self,
        d: &Driver<'_>,
        site: &Node,
        required: &std::collections::HashSet<u32>,
    ) -> bool {
        self.lengths.full()
            || !self.partial.is_empty()
                && patterns::list_complete(
                    d,
                    site,
                    &self.partial,
                    required,
                    self.lengths.fixed(),
                    self.lengths.open,
                )
    }
}

// The least spread width covers every larger length. Only
// unguarded, irrefutable items can cover a length on their own.
#[derive(Default)]
pub(in super::super) struct LengthSet {
    exact: std::collections::HashSet<usize>,
    open: Option<usize>,
    gap: usize,
}

impl LengthSet {
    pub fn add(&mut self, plan: &Plan) {
        self.add_width(plan.front + plan.back, plan.spread);
    }

    fn add_width(&mut self, width: usize, spread: bool) {
        if spread {
            self.open = Some(self.open.map_or(width, |old| old.min(width)));
        } else {
            self.exact.insert(width);
            // Every contiguous length is visited once, even if callers
            // query coverage after every arm.
            while self.exact.remove(&self.gap) {
                self.gap += 1;
            }
        }
    }

    fn fixed(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.gap).chain(self.exact.iter().copied())
    }

    pub fn full(&self) -> bool {
        self.open.is_some_and(|n| self.gap >= n)
    }
}
