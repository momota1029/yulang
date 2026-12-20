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
        let (Some((name, field)), Some(link), Some(params)) =
            (d.lib.render_site, d.link, d.parameters())
        else {
            return runs;
        };
        // Only the bundled paper renderer has the known text, math, join
        // and paragraph implementations. A local namesake is insufficient.
        if paragraphs.len() < 2
            || owner != Some(name)
            || name != "paper"
            || !d
                .shapes
                .get(name)
                .and_then(|s| s.types.get(field))
                .is_some_and(|site| link.in_typeset(site))
        {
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

fn inputs(params: &Parameters, doc: &Node, p: &Paragraph) -> Option<(Key, Vec<(Place, usize)>)> {
    let mut key = Key {
        inline: matches!(p, Paragraph::Inline(_)),
        leaves: Vec::new(),
    };
    let mut places = Vec::new();
    let mut add = |leaf: &Leaf| {
        let (value, kind) = match leaf {
            Leaf::Text { span, .. } => (Place::Text(doc.clone(), span.start), None),
            Leaf::Embedded(node) => {
                let expr = single_formula(&one(node, K::OperatorChain).ok()?)?;
                let kind = expr.kind();
                (Place::Formula(expr), Some(kind))
            }
        };
        let marker = Place::Site(doc.clone(), site(leaf).1.start);
        // Only a formula which the document plan proved hole-free has
        // a private scalar slot. Leave all other expressions untouched.
        for place in [marker, value] {
            let slot = *params.scalars.get(&place)?;
            places.push((place, slot));
        }
        key.leaves.push(kind);
        Some(())
    };
    match p {
        Paragraph::Inline(leaves) => leaves.iter().try_for_each(add)?,
        Paragraph::Standalone(node) => add(&Leaf::Embedded(node.clone()))?,
    }
    Some((key, places))
}
