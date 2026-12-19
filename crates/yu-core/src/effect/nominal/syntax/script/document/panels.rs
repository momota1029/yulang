//! Keep direct standard panel calls with the same input slots as render
//! sites. This is source metadata only, never a second name resolution.
use super::super::super::prelude::ScriptModule;
use super::*;
use std::ops::Range as Span;

pub(in super::super) struct Call {
    slot: Option<usize>,
    command: Option<Span<usize>>,
    // Relative to the command, whose body and preceding prose can move.
    literals: Option<[Span<usize>; 2]>,
}

impl Call {
    pub(super) fn rebind(&mut self, first: usize, values: &[Arc<str>]) {
        let Some(slot) = self.slot else { return };
        self.command = slot.checked_sub(first + 1).and_then(|i| {
            let range = values.get(i)?.strip_prefix("embed:")?;
            let (start, end) = range.split_once(':')?;
            Some(start.parse().ok()?..end.parse().ok()?)
        });
    }
}

impl Script {
    /// Source range and command-relative integer tokens for the native editor.
    #[doc(hidden)]
    pub fn panel_calls(
        &self,
    ) -> impl Iterator<Item = (Span<usize>, Option<[Span<usize>; 2]>)> + '_ {
        self.panel_calls
            .iter()
            .filter_map(|call| Some((call.command.clone()?, call.literals.clone())))
    }
}

impl Driver<'_> {
    pub(in super::super) fn record_panel_call(
        &mut self,
        env: &Env,
        callee: &Data,
        tail: &Node,
        args: &apply::Arguments,
    ) {
        if let Some(call) = self.panel_call(env, callee, tail, args)
            && let Some(reader) = &mut self.effects.manuscript
        {
            reader.panel_calls.push(call);
        }
    }

    fn panel_call(
        &self,
        env: &Env,
        callee: &Data,
        tail: &Node,
        args: &apply::Arguments,
    ) -> Option<Call> {
        let chain = tail.parent()?;
        let command = chain.parent()?;
        if command.kind() != K::YmInlineRef || env.get("place").is_some() {
            return None;
        }
        let [head, _] =
            super::super::super::children(&chain, [K::IdentifierExpression, K::CallTail]).ok()?;
        let (def, 0) = callee.definition()? else {
            return None;
        };
        let link = self.link?;
        if identifier(&head).ok()? != "place"
            || link.at(def.position?).program() != Some(ScriptModule::Slides)
            || !matches!(link.source_of(&command), Some(None))
            || !command.ancestors().any(|node| node.kind() == K::Manuscript)
        {
            return None;
        }
        let range: Span<usize> = command.text_range().into();
        // This mirrors document_site. Inside an opaque call with several
        // quoted arguments the cache key fixes the whole call and its
        // start offset, so embedded sites there are constants.
        let slot = self.parameters().and_then(|params| {
            command
                .ancestors()
                .find_map(|doc| params.scalars.get(&Place::Site(doc, range.start)).copied())
        });
        let token = |name| {
            let (_, rhs) = args
                .items
                .iter()
                .find(|(key, _)| key.as_deref() == Some(name))?;
            let literal = one(rhs, K::IntegerLiteral).ok()?;
            let digits = tokens(&literal).find(|t| t.kind() == K::Integer)?;
            let span: Span<usize> = digits.text_range().into();
            Some(span.start.checked_sub(range.start)?..span.end.checked_sub(range.start)?)
        };
        let literals = token("x").zip(token("y")).map(|(x, y)| [x, y]);
        Some(Call {
            slot,
            command: Some(range),
            literals,
        })
    }
}
