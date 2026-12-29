//! Reserve a distinct PC even for a literal or two adjacent bindings
//! which would otherwise have no instructions between them.
use super::*;
use crate::effect::nominal::syntax::trivia;
use debug::{Local, Point};

impl Compiler<'_> {
    pub(super) fn initializer(&mut self, body: &Node) {
        if self.debug.is_some() {
            let declaration = body.parent().and_then(|n| n.parent());
            self.statement(declaration.as_ref().unwrap_or(body));
        }
    }

    pub(super) fn statement(&mut self, node: &Node) {
        let Some(debug) = &mut self.debug else { return };
        if node.ancestors().last().as_ref() != Some(self.root) {
            return;
        }
        let Some(token) = node
            .descendants_with_tokens()
            .filter_map(|e| e.into_token())
            .find(|t| !trivia(t))
        else {
            return;
        };
        let pc = self.p.code.len();
        let level = self.scopes.len() - 1;
        let scope = &mut self.scopes[level];
        scope.point = Some(pc);
        debug.points.insert(
            pc,
            Point {
                offset: token.text_range().start().into(),
                function: scope.function,
                level,
                bindings: debug.active.last().copied(),
            },
        );
        self.emit(Instr::Jump(pc + 1));
    }

    pub(super) fn record_binding(&mut self, name: &str, binding: Binding) {
        let debug = self.debug.as_mut().unwrap();
        let (source, level) = match binding {
            Binding::Bound {
                src,
                level,
                access: Access::Value,
            } => (Some(src), level),
            // Preserve shadowing, without forcing suspended computations.
            _ => (None, self.scopes.len() - 1),
        };
        let previous = debug.active.last().copied();
        debug.active.push(debug.locals.len());
        debug.locals.push(Local {
            name: debug
                .spellings
                .get(name)
                .map_or(name, String::as_str)
                .to_owned(),
            level,
            source,
            previous,
        });
    }
}
