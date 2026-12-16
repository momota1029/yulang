//! Collect a quotation's dictionary requirements. Share only demands,
//! never the evaluation of an embedding or a renderer.
use super::super::super::super::yumark::{self, Leaf};
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Draw {
    Inline,
    Join,
    Block,
    Blocks,
}

#[derive(Default)]
struct Calls {
    text: Option<Id>,
    requested: HashMap<(Draw, Id), Id>,
    join: Option<Id>,
    paragraph: Option<Id>,
}

impl Source<'_, '_> {
    pub(super) fn quoted(&mut self, n: &Node, now: Id) -> Option<Id> {
        let plan = yumark::plan(n)
            .map_err(|e| self.schedule.invalid = Some(self.d.locate(n, e)))
            .ok()?;
        let value = *self.params.get(yumark::FORMAT)?;
        let mut calls = Calls::default();
        match plan {
            yumark::Plan::Single(p) => self.draw_run(n, now, value, p, &mut calls),
            yumark::Plan::Blocks(ps) => {
                let name = self
                    .d
                    .block_collection(self.position, n)
                    .map_err(|e| self.schedule.invalid = Some(self.d.locate(n, e)))
                    .ok()?;
                let id = self.d.attached.layouts.get(name)?.id;
                for p in ps {
                    self.draw_run(n, now, value, p.into(), &mut calls)?;
                }
                // The argument is blocks (Format.block f), including for
                // zero paragraphs. Resolve it from the receiver at use.
                let key = products::nominal(self.d, self.g, id, true)?;
                self.render(n, Draw::Blocks, value, key, now)
            }
        }
    }

    fn draw_run(
        &mut self,
        n: &Node,
        now: Id,
        value: Id,
        plan: yumark::RunPlan,
        calls: &mut Calls,
    ) -> Option<Id> {
        let method = if plan.method == "render_inline" {
            Draw::Inline
        } else {
            Draw::Block
        };
        let leaves = plan.leaves;
        let join = leaves.len() > 1;
        let mut result = None;
        for leaf in leaves {
            let (key, site) = match leaf {
                Leaf::Text { .. } => {
                    let text = *calls
                        .text
                        .get_or_insert_with(|| self.g.literal(Bound::scalar(Base::Str)));
                    (text, n.clone())
                }
                Leaf::Embedded(node) => (
                    self.ordered(now, |s, r| s.expr(&one(&node, K::OperatorChain).ok()?, r))?,
                    node,
                ),
            };
            // Retain every embedding's computation, but reuse the demand
            // when both the format and the element port are identical.
            let entry = (method, key);
            result = Some(if let Some(&id) = calls.requested.get(&entry) {
                id
            } else {
                let id = self.render(&site, method, value, key, now)?;
                calls.requested.insert(entry, id);
                id
            });
        }
        // All branches use the same receiver projection and row. A single
        // requirement suffices regardless of the number of dynamic calls.
        if join && calls.join.is_none() {
            calls.join = Some(self.render(n, Draw::Join, value, value, now)?);
        }
        let drawn = if join { calls.join? } else { result? };
        if !plan.paragraph {
            return Some(drawn);
        }
        // Every ordinary paragraph consumes Format.inline. This key
        // is shared even when the paragraphs end in different leaves.
        if calls.paragraph.is_none() {
            calls.paragraph = Some(self.render(n, Draw::Block, value, drawn, now)?);
        }
        calls.paragraph
    }

    fn render(&mut self, site: &Node, draw: Draw, value: Id, key: Id, now: Id) -> Option<Id> {
        let method = match draw {
            Draw::Inline => "render_inline",
            Draw::Join => "join_inline",
            Draw::Block | Draw::Blocks => "render_block",
        };
        let signature = if draw == Draw::Join {
            self.d.attached.join_inline()
        } else {
            self.d.attached.renderer(method)
        };
        let Some(signature) = signature else {
            self.schedule.invalid = Some(self.d.locate(site, unsupported(site)));
            return None;
        };
        let result = self.g.port();
        handler::Dot {
            owner: self.owner,
            site: (self.owner, site.text_range().start().into()),
            node: site.clone(),
            key: Field::Name(method.into()),
            index: Some((key, None)),
            in_arm: self.in_arm,
            action: now,
            value,
            now,
            result,
        }
        .select_input(
            self.g,
            Some(signature),
            &self.d.attached,
            draw == Draw::Blocks,
        )?;
        Some(result)
    }
}
