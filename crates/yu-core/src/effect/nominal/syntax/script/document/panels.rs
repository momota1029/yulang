//! Keep direct standard panel calls with the same input slots as render
//! sites. This is source metadata only, never a second name resolution.
use super::super::super::prelude::ScriptModule;
use super::*;
use std::ops::Range as Span;

pub(in super::super) struct Call {
    kind: Kind,
    slot: Option<usize>,
    command: Option<Span<usize>>,
    // Relative to the command, whose body and preceding prose can move.
    literals: Option<[Span<usize>; 2]>,
}

#[derive(PartialEq)]
enum Kind {
    Place,
    Slide,
    IndentedSlide,
    Pause,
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
    /// Resolved slide boundaries for matching against the actual render trace.
    #[doc(hidden)]
    pub fn slide_calls(&self) -> impl Iterator<Item = (Span<usize>, bool)> + '_ {
        self.panel_calls.iter().filter_map(|call| {
            (call.kind != Kind::Place).then_some((call.command.clone()?, call.kind == Kind::Pause))
        })
    }

    /// Slides whose outermost document has no closing brace.
    #[doc(hidden)]
    pub fn indented_slides(&self) -> impl Iterator<Item = Span<usize>> + '_ {
        self.panel_calls
            .iter()
            .filter(|call| call.kind == Kind::IndentedSlide)
            .filter_map(|call| call.command.clone())
    }

    /// Source range and command-relative integer tokens for the native editor.
    #[doc(hidden)]
    pub fn panel_calls(
        &self,
    ) -> impl Iterator<Item = (Span<usize>, Option<[Span<usize>; 2]>)> + '_ {
        self.panel_calls
            .iter()
            .filter(|call| call.kind == Kind::Place)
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
        let head = chain.first_child()?;
        if command.kind() != K::YmInlineRef || head.kind() != K::IdentifierExpression {
            return None;
        }
        let name = identifier(&head).ok()?;
        let kind = match &*name {
            "place" | "overlay" if args.named_end > 0 => Kind::Place,
            "slide" | "frame" => Kind::Slide,
            "pause" => Kind::Pause,
            _ => return None,
        };
        let (def, 0) = callee.definition()? else {
            return None;
        };
        let link = self.link?;
        if !matches!(
            link.at(def.position?).program(),
            Some(ScriptModule::Slides | ScriptModule::Beamer | ScriptModule::FrameTheme)
        ) {
            return None;
        }
        let depth = command
            .ancestors()
            .skip(1)
            .filter(|n| n.kind() == K::YmInlineRef)
            .count();
        if env.get(&name).is_some()
            || (kind == Kind::Slide && depth != 0)
            // A pause may occur inside a list or a font-size group. The
            // renderer also checks for a unique, ordered trace within a
            // direct frame before accepting any of its insertion points.
            || (kind == Kind::Pause && depth == 0)
            || (kind == Kind::Place
                && super::super::super::children(&chain, [K::IdentifierExpression, K::CallTail])
                    .is_err())
            || !matches!(link.source_of(&command), Some(None))
            || !command.ancestors().any(|node| node.kind() == K::Manuscript)
        {
            return None;
        }
        let range: Span<usize> = command.text_range().into();
        // Mirror document_site for every argument. Only opaque expressions
        // whose key pins the entire call and its offset have fixed sites.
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
        // The opening delimiter became the format parameter during
        // projection. Only a braced block has a direct closing token.
        let kind = if kind == Kind::Slide
            && args.items.last().is_some_and(|(_, arg)| {
                arg.first_child()
                    .filter(|n| n.kind() == K::LambdaExpression)
                    .and_then(|n| n.last_child())
                    .filter(|n| n.kind() == K::BlockDocumentExpression)
                    .and_then(|n| n.last_child_or_token())
                    .is_some_and(|tail| tail.kind() == K::YmDoc)
            }) {
            Kind::IndentedSlide
        } else {
            kind
        };
        Some(Call {
            kind,
            slot,
            command: Some(range),
            literals,
        })
    }
}
