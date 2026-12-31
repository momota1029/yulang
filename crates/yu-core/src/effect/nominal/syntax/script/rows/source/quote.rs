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

// A positional call can omit a leading record. Wait for the ordinary
// argument plan to identify its result before choosing how to draw it.
#[derive(Clone)]
pub(in super::super) struct BlockDraw {
    format: Id,
    result: Id,
    now: Id,
    site: Node,
    role: Arc<attached::Signature>,
    contract: attached::Contract,
}

impl BlockDraw {
    pub(in super::super) fn resolve(self, g: &mut Graph, key: Id) {
        if g.is_block_document(key) {
            let output = g.call(key, self.format, None, self.now);
            g.flow(output, self.result);
        } else {
            let rows = handler::method_rows(g, &self.contract, self.now);
            g.keyed_sites.push(self.site);
            g.elements.push((
                self.format,
                Some(Selector {
                    collection: false,
                    explicit: false,
                    consumed: Box::default(),
                    member: None,
                    port: key,
                    declaration: Some(self.role),
                    rows,
                }),
                self.result,
            ));
        }
    }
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
        let mut calls = Calls::default();
        if let yumark::Plan::Scoped(steps) = plan {
            let mut env = self.params.clone();
            let mut row = now;
            let mut count = 0;
            let mut drawn = None;
            for step in steps {
                match step {
                    yumark::Step::Define(item) => {
                        if super::super::super::super::modules::function(&item) {
                            let group = bindings::Group::read(self.d, self.position, &item)
                                .map_err(|e| self.schedule.invalid = Some(self.d.locate(&item, e)))
                                .ok()?;
                            self.local_functions(&mut env, &group)?;
                            self.g.local_groups.push((item, group));
                        } else {
                            self.local_value(&mut env, &item, &mut row)?;
                        }
                    }
                    yumark::Step::Draw(p) => {
                        let mut scope = self.scoped(&env);
                        let run = yumark::RunPlan::from(p);
                        if n.kind() == K::Manuscript {
                            // The source tail has no renderer until a particular
                            // format is selected. Check all its lexical reads.
                            for leaf in run.leaves {
                                let Leaf::Embedded(node) = leaf else { continue };
                                if let Some(expr) = scope
                                    .d
                                    .manuscript_expression(&node)
                                    .map_err(|e| {
                                        scope.schedule.invalid = Some(scope.d.locate(&node, e))
                                    })
                                    .ok()?
                                {
                                    scope.expr(&expr, row)?;
                                }
                            }
                        } else {
                            let f = *env.get(yumark::FORMAT)?;
                            drawn = Some(scope.draw_run(n, row, f, run, &mut calls)?);
                        }
                        count += 1;
                    }
                }
            }
            if n.kind() == K::Manuscript {
                return Some(self.g.literal(Bound::UNIT));
            }
            if count == 1 {
                return drawn;
            }
            return self.pack_blocks(n, row, *env.get(yumark::FORMAT)?);
        }
        let value = *self.params.get(yumark::FORMAT)?;
        match plan {
            yumark::Plan::Single(p) => self.draw_run(n, now, value, p, &mut calls),
            yumark::Plan::Scoped(_) => unreachable!(),
            yumark::Plan::Blocks(ps) => {
                for p in ps {
                    self.draw_run(n, now, value, p.into(), &mut calls)?;
                }
                self.pack_blocks(n, now, value)
            }
        }
    }

    fn pack_blocks(&mut self, n: &Node, now: Id, value: Id) -> Option<Id> {
        let name = self
            .d
            .block_collection(self.position, n)
            .map_err(|e| self.schedule.invalid = Some(self.d.locate(n, e)))
            .ok()?;
        let id = self.d.attached.layouts.get(name)?.id;
        let key = products::nominal(self.d, self.g, id, true)?;
        self.render(n, Draw::Blocks, value, key, now)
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
            // The quotation already produces Format.block. Applying it
            // here also puts its latent effects on this draw, once per use.
            if method == Draw::Block && self.g.is_block_document(key) {
                return Some(self.g.call(key, value, None, now));
            }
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
            self.d.attached.join_inline(site)
        } else {
            self.d.attached.renderer(method, site)
        };
        let Some(signature) = signature else {
            self.schedule.invalid = Some(self.d.locate(site, unsupported(site)));
            return None;
        };
        let result = self.g.port();
        if draw == Draw::Block
            && signature.0.unary.is_none()
            && signature.1.wrapper.is_none()
            && let Some(call) = self
                .g
                .pending_calls
                .iter_mut()
                .rev()
                .find(|call| call.result == key)
        {
            call.block_draws.push(BlockDraw {
                format: value,
                result,
                now,
                site: site.clone(),
                role: signature.0.clone(),
                contract: signature.1.clone(),
            });
            return Some(result);
        }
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

impl Source<'_, '_> {
    pub(super) fn formula(&mut self, n: &Node, now: Id) -> Option<Id> {
        let id = self.d.attached.layouts.get("math")?.id;
        let plan = self
            .d
            .formula_plan(n)
            .map_err(|e| self.schedule.invalid = Some(self.d.locate(n, e)))
            .ok()?;
        for part in plan.parts() {
            if let yumark::math::Part::Embed(expr) = part {
                let key = self.ordered(now, |s, r| s.expr(expr, r))?;
                let expected = products::nominal(self.d, self.g, id, false)?;
                self.g.flow(key, expected);
            }
        }
        products::nominal(self.d, self.g, id, true)
    }
}
