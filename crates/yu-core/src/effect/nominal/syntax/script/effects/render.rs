//! §7.6, RecursiveRendering.run_iff. Recursive slots have a finite
//! table, but the depth of a particular value is only known at run
//! time. Return the text and its exposed-space bit in the same packet.
use super::*;
use crate::recursive::branch::handlers::{Call, Closing};
use product::Rendering;

#[derive(Clone)]
pub(super) struct Renderer {
    root: usize,
    owner: usize,
    input: usize,
    output: Rc<[escape::Alternative]>,
}

impl Driver<'_> {
    pub(super) fn render_tree(
        &mut self,
        slot: usize,
        site: &Node,
        mode: Rendering,
    ) -> Check<(Expr, Expr)> {
        let root = self.effects.origin(slot);
        let renderer = match self.effects.renderers.iter().find(|r| r.root == root) {
            Some(r) => r.clone(),
            None => self.define_renderer(root, site, mode)?,
        };
        let dest = self.opaque(Kind::Closure);
        self.effects.closures.insert(dest, renderer.output);
        self.emit_control(Control::Invoke(Call {
            owner: renderer.owner,
            args: vec![(renderer.input, slot)],
            dest,
            between: Vec::new(),
            protection: Vec::new(),
            hidden: Default::default(),
        }));
        let out = self.open_result(Port::Product(dest), None, site)?;
        let (text, space) = Self::read_constructor_rendering(out, true, site)?;
        Ok((text, space.ok_or_else(|| mismatch(site))?))
    }

    fn define_renderer(&mut self, root: usize, site: &Node, mode: Rendering) -> Check<Renderer> {
        let owner = self.steps.len();
        let first = self.cells.len();
        self.steps.push(Step::Jump(usize::MAX));
        let input = self.copy_closure(root, site)?;
        let staging =
            Data::Tuple(vec![self.live_cell(Base::Str), self.live_cell(Base::Bool)].into());
        let recipe = self.recipe(staging.clone(), site)?;
        let tag = recipe.tag;
        let renderer = Renderer {
            root,
            owner,
            input,
            output: Rc::from([recipe]),
        };
        self.effects.renderers.push(renderer.clone());
        let body = self.dispatch(input, site, |d, v| {
            let pair = d.render_constructor(&v, site, mode, &mut Vec::new(), true)?;
            Ok(d.store_constructor_rendering(pair))
        });
        self.effects.renderers.pop();
        self.write(&staging, body?, site)?;
        let result = self.opaque(Kind::Closure);
        self.emit_control(Control::Closing(Closing::Make { tag, to: result }));
        self.close_procedure(owner, first, result);
        Ok(renderer)
    }
}
