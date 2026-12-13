//! A list literal and one integer index. Every element contributes a
//! lower bound even if the particular subscript will terminate the run.
use super::super::children;
use super::*;

impl Prelude {
    /// Compile a closed literal lookup without requiring a state handler.
    pub fn compile_index(
        &self,
        text: Arc<str>,
        center: u64,
        target: Term,
        problem: Problem,
    ) -> Result<Exit<Program>, Diagnostic> {
        self.subscript(&self.parse(text)?, center, target, problem)
    }

    pub(super) fn subscript(
        &self,
        root: &Node,
        center: u64,
        target: Term,
        mut problem: Problem,
    ) -> Result<Exit<Program>, Diagnostic> {
        let expr = one(root, K::OperatorChain)?;
        let [list, tail] = children(&expr, [K::ListExpression, K::IndexTail])?;
        let pos = one(&one(&tail, K::IndexItem)?, K::OperatorChain)?;
        let position = self.integer(&pos)?;
        let mut items = Vec::new();
        let element = Term::Hole(center);
        for item in list.children() {
            if item.kind() != K::OperatorChain {
                return Err(unsupported(&item));
            }
            items.push(literal(&item, element.clone(), &mut problem)?);
        }
        problem.inequalities.push((element, target));
        let result = crate::fatal::index(&items, &position).map(|v| *v);
        closed(root, problem, result)
    }
}
