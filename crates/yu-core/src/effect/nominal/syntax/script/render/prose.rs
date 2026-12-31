//! Lower a variable number of ordinary text paragraphs to the same loop
//! and list operations as a user-written traversal. The fixed blocks
//! remain interleaved, so handlers see the original order of calls.
use super::super::super::operators::Infix;
use super::*;

impl Driver<'_> {
    pub(super) fn draw_segments(
        &mut self,
        env: &mut Env,
        n: &Node,
        format: Format,
        ps: Vec<yumark::Paragraph>,
        segments: &document::Segments,
    ) -> Check<Data> {
        let gaps = &segments.gaps;
        if segments.paper && !self.bundled_paper(format.owner()) {
            return Err(unsupported(n));
        }
        let name = self.block_collection(env.position, n)?.to_owned();
        let blocks = self.block_list(n, &format.value, Vec::new())?;
        // The text slot may initially be empty. A format that cannot draw
        // text must still pass the ordinary compiler on its actual input.
        self.attached
            .renderer("render_inline", n)
            .ok_or_else(|| unsupported(n))?;
        // One loop body per manuscript, even when most gaps are empty.
        // At entry to gap i exactly i fixed blocks have been drawn.
        let column = |i: usize| Data::Columns(gaps[i].clone());
        let gap = self.snapshot(&column(0), n)?;
        let number = |i: usize| Expr::Literal(Value::Num(i.into()));
        let index = self.push(number(0), Event::Private);
        let head = self.steps.len();
        self.traverse(gap.clone(), n, |d, row, _| {
            d.draw_row(env, n, &format, &blocks, segments, row)
        })?;
        if !ps.is_empty() {
            let mut runs = document::FormulaRuns::new(self, n, format.owner(), &ps);
            let mut shared = document::InlineBodies::for_blocks(self, format.owner(), &ps);
            let dispatch = self.steps.len();
            self.steps.push(Step::Jump(usize::MAX));
            let mut targets = Vec::with_capacity(ps.len() + 1);
            for (i, p) in ps.into_iter().enumerate() {
                targets.push(self.steps.len());
                let advance = |d: &mut Self| {
                    d.write(&gap, column(i + 1), n)?;
                    let next = d.store(Base::Int, number(i + 1));
                    d.write(&Data::Scalar(Base::Int, index.clone()), next, n)
                };
                let draw = |d: &mut Self| {
                    let item =
                        d.draw_run(env, n, &format, Drawing::Full(p.into()), shared.as_mut())?;
                    d.append_block(n, &format, &blocks, item)
                };
                let target = runs.target(self, i, head, advance, draw)?;
                self.steps.push(Step::Jump(target));
            }
            if let Some(bodies) = shared {
                bodies.finish(self);
            }
            targets.push(self.steps.len());
            self.steps[dispatch] = Step::Switch {
                index: self.slot(index),
                targets: targets.into_boxed_slice(),
            };
        }
        self.render_blocks(env, n, format.value, name, blocks)
    }

    // Every input row draws exactly one item. The fixed runs between
    // gaps use draw_run and never branch on an input tag.
    fn draw_row(
        &mut self,
        env: &mut Env,
        n: &Node,
        format: &Format,
        blocks: &Data,
        segments: &document::Segments,
        row: Data,
    ) -> Check<()> {
        let Data::Tuple(pair) = row else {
            unreachable!()
        };
        let value = pair[0].clone().require(Base::Str, n)?;
        let site = pair[1].clone().require(Base::Str, n)?;
        // Empty markers are plain text. Avoid testing the other
        // alternatives on the most common path.
        let block = if segments.paper {
            let tag = Data::Scalar(Base::Str, product::text(""));
            let plain = self.binary(pair[2].clone(), Infix::Eq, tag, n, None)?;
            Some(self.unless(plain, n)?)
        } else {
            None
        };
        let text = Data::Scalar(Base::Str, value.clone());
        let drawn = self.draw_leaf(env, n, format, "render_inline", text, n, |_| site.clone())?;
        let item = self.draw_paragraph(env, n, format, drawn)?;
        self.append_block(n, format, blocks, item)?;
        let Some(otherwise) = block else {
            return Ok(());
        };
        let done = self.steps.len();
        self.steps.push(Step::Jump(usize::MAX));
        self.patch(otherwise);
        let draw = |d: &mut Self, env: &mut Env, key| {
            let drawn = d.draw_leaf(env, n, format, "render_block", key, n, |_| site.clone())?;
            d.append_block(n, format, blocks, drawn)
        };
        let test = if segments.heading.is_some() {
            let tag = Data::Scalar(Base::Str, product::text("math"));
            let formula = self.binary(pair[2].clone(), Infix::Eq, tag, n, None)?;
            Some(self.unless(formula, n)?)
        } else {
            None
        };
        let key = self.formula_value(value.clone(), n)?;
        draw(self, env, key)?;
        if let (Some(h), Some(test)) = (&segments.heading, test) {
            let end = self.steps.len();
            self.steps.push(Step::Jump(usize::MAX));
            self.patch(test);
            let marker = pair[2].clone().require(Base::Str, n)?;
            let key = self.draw_heading(env, h, marker, pair[3].clone(), value)?;
            draw(self, env, key)?;
            self.patch(end);
        }
        self.patch(done);
        Ok(())
    }

    fn append_block(&mut self, n: &Node, format: &Format, blocks: &Data, item: Data) -> Check<()> {
        let one = self.block_list(n, &format.value, vec![item])?;
        let next = self.binary(blocks.clone(), Infix::Add, one, n, None)?;
        self.write(blocks, next, n)
    }
}
