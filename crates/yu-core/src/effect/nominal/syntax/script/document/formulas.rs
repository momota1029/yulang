//! Share a drawing body within one expansion of one manuscript. A caller
//! supplies fresh site and value slots, never a previously drawn result.
use super::*;
use yumark::Paragraph;

#[derive(Default)]
pub(in super::super) struct FormulaRuns {
    calls: HashMap<usize, Call>,
    bodies: Vec<Option<Body>>,
}

struct Call {
    group: usize,
    inputs: Vec<(Place, usize)>,
}

struct Body {
    base: usize,
    entry: usize,
}

impl FormulaRuns {
    pub(in super::super) fn new(
        d: &Driver<'_>,
        doc: &Node,
        owner: Option<&str>,
        paragraphs: &[Paragraph],
    ) -> Self {
        let mut runs = Self::default();
        let Some(params) = d.parameters() else {
            return runs;
        };
        if paragraphs.len() < 2 || !d.bundled_paper(owner) {
            return runs;
        }
        let mut groups = HashMap::new();
        for (i, paragraph) in paragraphs.iter().enumerate() {
            if let Some((key, places)) = inputs(params, doc, paragraph) {
                groups.entry(key).or_insert_with(Vec::new).push((i, places));
            }
        }
        for occurrences in groups.into_values().filter(|g| g.len() > 1) {
            let group = runs.bodies.len();
            runs.bodies.push(None);
            for (i, inputs) in occurrences {
                runs.calls.insert(i, Call { group, inputs });
            }
        }
        runs
    }

    /// A shared body always returns to the gap loop. Prepare the next
    /// gap and index in each caller, before entering it.
    pub(in super::super) fn target<'a>(
        &mut self,
        d: &mut Driver<'a>,
        i: usize,
        head: usize,
        advance: impl FnOnce(&mut Driver<'a>) -> Check<()>,
        draw: impl FnOnce(&mut Driver<'a>) -> Check<()>,
    ) -> Check<usize> {
        let Some(Call { group, inputs }) = self.calls.remove(&i) else {
            draw(d)?;
            advance(d)?;
            return Ok(head);
        };
        advance(d)?;
        if let Some(body) = &self.bodies[group] {
            for (j, (_, slot)) in inputs.into_iter().enumerate() {
                d.steps.push(Step::Set {
                    to: body.base + j,
                    from: slot - 1,
                });
            }
            return Ok(body.entry);
        }
        // Keep the original slots intact for edits and subsequent drawings.
        // Redirect only this first expansion to the fresh private copies.
        let base = d.cells.len();
        for &(_, slot) in &inputs {
            d.push(Expr::Read(slot), Event::Private);
        }
        self.bodies[group] = Some(Body {
            base,
            entry: d.steps.len(),
        });
        bind(d, &inputs, Some(base));
        let result = draw(d);
        bind(d, &inputs, None);
        result.map(|()| head)
    }
}

fn bind(d: &mut Driver<'_>, inputs: &[(Place, usize)], base: Option<usize>) {
    let params = d
        .effects
        .manuscript
        .as_mut()
        .and_then(|r| r.parameters.as_mut())
        .expect("a shared paragraph has document inputs");
    for (i, (place, original)) in inputs.iter().enumerate() {
        *params.scalars.get_mut(place).unwrap() = base.map_or(*original, |start| start + i + 1);
    }
}

#[derive(Hash, PartialEq, Eq)]
struct Key {
    inline: bool,
    leaves: Vec<Option<K>>,
}

type Pair = [(Place, usize); 2];

fn arguments(params: &Parameters, doc: &Node, leaf: &Leaf) -> Option<(Option<K>, Pair)> {
    let (value, kind) = match leaf {
        Leaf::Text { span, .. } => (Place::Text(doc.clone(), span.start), None),
        Leaf::Embedded(node) => {
            let expr = single_formula(&one(node, K::OperatorChain).ok()?)?;
            let kind = expr.kind();
            (Place::Formula(expr), Some(kind))
        }
    };
    let marker = Place::Site(doc.clone(), site(leaf).1.start);
    // Only a formula which the document plan proved hole-free has a
    // private scalar slot. Leave all other expressions untouched.
    let position = *params.scalars.get(&marker)?;
    let slot = *params.scalars.get(&value)?;
    Some((kind, [(marker, position), (value, slot)]))
}

fn inputs(params: &Parameters, doc: &Node, p: &Paragraph) -> Option<(Key, Vec<(Place, usize)>)> {
    let mut key = Key {
        inline: matches!(p, Paragraph::Inline(_)),
        leaves: Vec::new(),
    };
    let mut places = Vec::new();
    let mut add = |leaf: &Leaf| {
        let (kind, pair) = arguments(params, doc, leaf)?;
        places.extend(pair);
        key.leaves.push(kind);
        Some(())
    };
    match p {
        Paragraph::Inline(leaves) => leaves.iter().try_for_each(add)?,
        Paragraph::Standalone(node) => add(&Leaf::Embedded(node.clone()))?,
    }
    Some((key, places))
}

// Keep the same postorder tree, including every typography read and
// every join. A return site snapshots the result before the next leaf
// can overwrite it. Only siblings in one unscoped block sequence share
// a receiver and handler context. Nested quotations and local definitions
// start new bodies, even if their dictionary types happen to match.
#[derive(Default)]
pub(in super::super) struct InlineBodies {
    bodies: [Option<Inline>; 3],
}

struct Inline {
    base: usize,
    entry: usize,
    dispatch: usize,
    result: Data,
    targets: Vec<usize>,
}

impl InlineBodies {
    pub(in super::super) fn for_blocks(
        d: &Driver<'_>,
        owner: Option<&str>,
        ps: &[Paragraph],
    ) -> Option<Self> {
        if ps.len() < 2 {
            return None;
        }
        let count = ps
            .iter()
            .filter_map(|p| match p {
                Paragraph::Inline(xs) => Some(xs.len()),
                Paragraph::Standalone(_) => None,
            })
            .take(6)
            .sum();
        Self::for_run(d, owner, "render_inline", count)
    }

    pub(in super::super) fn for_run(
        d: &Driver<'_>,
        owner: Option<&str>,
        method: &str,
        count: usize,
    ) -> Option<Self> {
        (count >= 6
            && method == "render_inline"
            && d.parameters().is_some()
            && d.cps.is_none()
            && d.bundled_paper(owner))
        .then(Self::default)
    }

    pub(in super::super) fn draw<'a>(
        &mut self,
        d: &mut Driver<'a>,
        doc: &Node,
        leaf: &Leaf,
        emit: impl FnOnce(&mut Driver<'a>) -> Check<Data>,
    ) -> Check<Option<Data>> {
        let Some((kind, inputs)) = arguments(d.parameters().unwrap(), doc, leaf) else {
            return Ok(None);
        };
        let i = match kind {
            None => 0,
            Some(K::InlineMathExpression) => 1,
            Some(K::BlockMathExpression) => 2,
            _ => return Ok(None),
        };
        let index = |n: usize| Expr::Literal(Value::Num(n.into()));
        let body = if let Some(body) = &mut self.bodies[i] {
            for (j, (_, slot)) in inputs.iter().enumerate() {
                d.steps.push(Step::Set {
                    to: body.base + j,
                    from: slot - 1,
                });
            }
            let from = d.slot(index(body.targets.len()));
            d.steps.push(Step::Set {
                to: body.base + 2,
                from,
            });
            d.steps.push(Step::Jump(body.entry));
            body
        } else {
            let base = d.cells.len();
            for &(_, slot) in &inputs {
                d.push(Expr::Read(slot), Event::Private);
            }
            d.push(index(0), Event::Private);
            let entry = d.steps.len();
            bind(d, &inputs, Some(base));
            let result = emit(d);
            bind(d, &inputs, None);
            let result = result?;
            let dispatch = d.steps.len();
            d.steps.push(Step::Jump(usize::MAX));
            self.bodies[i].insert(Inline {
                base,
                entry,
                dispatch,
                result,
                targets: Vec::new(),
            })
        };
        body.targets.push(d.steps.len());
        d.snapshot(&body.result, doc).map(Some)
    }

    pub(in super::super) fn finish(self, d: &mut Driver<'_>) {
        for body in self.bodies.into_iter().flatten() {
            d.steps[body.dispatch] = Step::Switch {
                index: body.base + 2,
                targets: body.targets.into_boxed_slice(),
            };
        }
    }
}
