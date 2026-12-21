use crate::{operator_table::BindingPower, syntax_kind::SyntaxKind};

use crate::cursor::SyntaxOutput;

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct LeadingTrivia(Box<[Trivia]>);

impl LeadingTrivia {
    pub(crate) fn ordinary(parts: Box<[Trivia]>) -> Self {
        Self(parts)
    }

    #[cfg(test)]
    pub(crate) fn view(&self) -> LeadingView<'_> {
        LeadingView {
            physical: &self.0,
            first_unemitted: 0,
        }
    }

    pub(crate) fn emit(&self, output: &mut dyn SyntaxOutput) {
        for part in &self.0 {
            output.token(trivia_syntax_kind(part.kind).into(), &part.text);
        }
    }

    fn into_physical(self) -> Box<[Trivia]> {
        self.0
    }
}

/// Fenced owners build physical leading parts locally and can only hand the
/// completed collection to `Item::finish`. It cannot enter `Item::plain` or a
/// detached ordinary-trivia emitter.
#[derive(Default)]
pub(crate) struct PhysicalLeadingTrivia(Vec<Trivia>);

impl PhysicalLeadingTrivia {
    #[cfg(test)]
    pub(crate) fn from_ordinary(leading: LeadingTrivia) -> Self {
        Self(leading.0.into_vec())
    }

    pub(crate) fn push_ordinary(&mut self, trivia: Trivia) {
        // One run of horizontal space usually completes the leading
        // sequence. Its boxed slice can then keep the original allocation.
        if self.0.is_empty() && trivia.kind == TriviaKind::Whitespace {
            self.0.reserve_exact(1);
        }
        self.0.push(trivia);
    }

    pub(crate) fn push_quote_prefix(&mut self, text: Box<str>) {
        self.0.push(Trivia {
            kind: TriviaKind::YmQuotePrefix,
            text,
        });
    }

    pub(crate) fn view(&self) -> LeadingView<'_> {
        LeadingView {
            physical: &self.0,
            first_unemitted: 0,
        }
    }

    pub(crate) fn into_ordinary(self) -> LeadingTrivia {
        LeadingTrivia::ordinary(self.0.into_boxed_slice())
    }

    fn into_boxed(self) -> Box<[Trivia]> {
        self.0.into_boxed_slice()
    }
}

#[derive(Clone, Copy)]
pub(crate) struct LeadingView<'item> {
    physical: &'item [Trivia],
    first_unemitted: usize,
}

impl<'item> LeadingView<'item> {
    fn remaining_physical(self) -> impl Iterator<Item = &'item Trivia> {
        self.physical[self.first_unemitted..].iter()
    }

    pub(crate) fn has_ordinary_trivia(self) -> bool {
        self.remaining_physical()
            .any(|part| part.kind != TriviaKind::YmQuotePrefix)
    }

    pub(crate) fn is_grammar_empty(self) -> bool {
        !self.has_ordinary_trivia()
    }

    #[cfg(test)]
    pub(crate) fn is_adjacent(self) -> bool {
        self.is_grammar_empty()
    }

    pub(crate) fn has_ordinary_newline(self) -> bool {
        self.remaining_physical()
            .any(|part| part.kind == TriviaKind::Newline)
    }

    pub(crate) fn has_ordinary_horizontal_gap(self) -> bool {
        self.remaining_physical()
            .any(|part| part.kind == TriviaKind::Whitespace)
    }

    pub(crate) fn indentation_after_newline(self) -> Option<usize> {
        indentation_after_newline(
            self.remaining_physical()
                .filter(|part| part.kind != TriviaKind::YmQuotePrefix),
        )
    }

    pub(crate) fn contains_line_break(self) -> bool {
        self.remaining_physical()
            .filter(|part| part.kind != TriviaKind::YmQuotePrefix)
            .any(|part| part.text.contains(['\r', '\n']))
    }

    /// A Pattern ML application gap may cross layout only when every physical
    /// line continuation stays deeper than the enclosing Pattern baseline.
    ///
    /// This deliberately scans the complete maximal trivia run rather than
    /// observing only its final newline: a newline embedded in a block comment
    /// is still a physical continuation that owns a layout decision.
    pub(crate) fn gml_continues_deeper_than(self, baseline: usize) -> bool {
        let mut after_newline = false;
        let mut indentation = 0usize;
        let mut previous_was_cr = false;

        for part in self
            .remaining_physical()
            .filter(|part| part.kind != TriviaKind::YmQuotePrefix)
        {
            for character in part.text.chars() {
                match character {
                    '\r' => {
                        if after_newline && indentation <= baseline {
                            return false;
                        }
                        after_newline = true;
                        indentation = 0;
                        previous_was_cr = true;
                    }
                    '\n' if previous_was_cr => previous_was_cr = false,
                    '\n' => {
                        if after_newline && indentation <= baseline {
                            return false;
                        }
                        after_newline = true;
                        indentation = 0;
                        previous_was_cr = false;
                    }
                    character if after_newline && character.is_whitespace() => {
                        indentation += 1;
                        previous_was_cr = false;
                    }
                    _ => {
                        if after_newline && indentation <= baseline {
                            return false;
                        }
                        after_newline = false;
                        previous_was_cr = false;
                    }
                }
            }
        }

        !after_newline || indentation > baseline
    }

    pub(crate) fn remaining_physical_parts(self) -> usize {
        self.physical.len() - self.first_unemitted
    }

    pub(crate) fn cut_after_last_ordinary_newline(self) -> Option<usize> {
        self.remaining_physical()
            .enumerate()
            .filter(|(_, part)| part.kind == TriviaKind::Newline)
            .map(|(offset, _)| self.first_unemitted + offset + 1)
            .last()
    }

    /// Returns the physical-part boundary immediately after the first
    /// un-emitted ordinary newline.  Grammar owners which give each physical
    /// newline its own structural role can consume one separator at a time
    /// without exposing or rebuilding the remaining leading trivia.
    pub(crate) fn cut_after_first_ordinary_newline(self) -> Option<usize> {
        self.remaining_physical()
            .enumerate()
            .find(|(_, part)| part.kind == TriviaKind::Newline)
            .map(|(offset, _)| self.first_unemitted + offset + 1)
    }
}

fn indentation_after_newline<'a>(parts: impl Iterator<Item = &'a Trivia>) -> Option<usize> {
    let mut saw_newline = false;
    let mut at_line_start = false;
    let mut indentation = 0usize;
    for part in parts {
        match part.kind {
            TriviaKind::Newline => {
                saw_newline = true;
                at_line_start = true;
                indentation = 0;
            }
            TriviaKind::Whitespace if at_line_start => {
                indentation += part.text.chars().count();
            }
            TriviaKind::YmQuotePrefix => {
                unreachable!("ordinary parts exclude quote prefixes")
            }
            _ => at_line_start = false,
        }
    }
    saw_newline.then_some(indentation)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Trivia {
    kind: TriviaKind,
    text: Box<str>,
}

impl Trivia {
    pub(crate) fn whitespace(text: Box<str>) -> Self {
        Self {
            kind: TriviaKind::Whitespace,
            text,
        }
    }

    pub(crate) fn newline(text: Box<str>) -> Self {
        Self {
            kind: TriviaKind::Newline,
            text,
        }
    }

    pub(crate) fn line_comment(text: Box<str>) -> Self {
        Self {
            kind: TriviaKind::LineComment,
            text,
        }
    }

    pub(crate) fn block_comment(text: Box<str>) -> Self {
        Self {
            kind: TriviaKind::BlockComment,
            text,
        }
    }

    pub(crate) fn has_line_feed(&self) -> bool {
        self.kind == TriviaKind::Newline && self.text.ends_with('\n')
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TriviaKind {
    Whitespace,
    Newline,
    LineComment,
    BlockComment,
    YmQuotePrefix,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TokenKind {
    Identifier,
    SigilIdentifier,
    Integer,
    Float,
    Operator,
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    Comma,
    Semicolon,
    Dot,
    DotDot,
    PatternRangeStart,
    Arrow,
    Backslash,
    Colon,
    Equals,
    Forall,
    EffectRowApostrophe,
    DocumentApostrophe,
    PolymorphicVariantColon,
    PatternSymbolColon,
    ExpressionSymbolColon,
    PathSeparator,
    Pipe,
    Unknown,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Token {
    pub(crate) kind: TokenKind,
    pub(crate) text: Box<str>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct OperatorToken {
    pub(crate) text: Box<str>,
    pub(crate) use_: OperatorUse,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum OperatorUse {
    Prefix(BindingPower),
    Infix {
        left: BindingPower,
        right: BindingPower,
    },
    Suffix(BindingPower),
    Nullfix,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Payload {
    Token(Token),
    Operator(OperatorToken),
    Boundary(PendingBoundary),
    Eof,
}

#[derive(Clone, Copy)]
pub(crate) struct PayloadView<'item> {
    payload: &'item Payload,
    unmatched_boundary: Option<&'item PendingBoundary>,
}

impl<'item> PayloadView<'item> {
    pub(crate) fn token_kind(self) -> Option<TokenKind> {
        if self.unmatched_boundary.is_some() {
            return None;
        }
        match self.payload {
            Payload::Token(token) => Some(token.kind),
            Payload::Operator(_) | Payload::Boundary(_) | Payload::Eof => None,
        }
    }

    pub(crate) fn operator_use(self) -> Option<&'item OperatorUse> {
        if self.unmatched_boundary.is_some() {
            return None;
        }
        match self.payload {
            Payload::Operator(operator) => Some(&operator.use_),
            Payload::Token(_) | Payload::Boundary(_) | Payload::Eof => None,
        }
    }

    pub(crate) fn spelling(self) -> Option<&'item str> {
        if self.unmatched_boundary.is_some() {
            return None;
        }
        match self.payload {
            Payload::Token(token) => Some(&token.text),
            Payload::Operator(operator) => Some(&operator.text),
            Payload::Boundary(_) | Payload::Eof => None,
        }
    }

    pub(crate) fn is_boundary(self) -> bool {
        self.unmatched_boundary.is_some() || matches!(self.payload, Payload::Boundary(_))
    }

    pub(crate) fn is_eof(self) -> bool {
        matches!(self.payload, Payload::Eof)
    }

    pub(crate) fn is_eof_after_trivia_boundary(self) -> bool {
        matches!(
            self.payload,
            Payload::Boundary(boundary) if boundary.kind() == &Boundary::EofAfterTrivia
        )
    }

    pub(crate) fn pending_boundary(self) -> Option<&'item PendingBoundary> {
        if self.unmatched_boundary.is_some() {
            return self.unmatched_boundary;
        }
        match self.payload {
            Payload::Boundary(boundary) => Some(boundary),
            Payload::Token(_) | Payload::Operator(_) | Payload::Eof => None,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PendingBoundary {
    inspected: std::ops::Range<usize>,
    kind: Boundary,
}

impl PendingBoundary {
    pub(crate) fn new(inspected: std::ops::Range<usize>, kind: Boundary) -> Self {
        assert!(inspected.start <= inspected.end);
        Self { inspected, kind }
    }

    pub(crate) fn coordinate(&self) -> usize {
        self.inspected.start
    }

    #[cfg(test)]
    pub(crate) fn inspected(&self) -> &std::ops::Range<usize> {
        &self.inspected
    }

    pub(crate) fn kind(&self) -> &Boundary {
        &self.kind
    }

    #[cfg(test)]
    pub(crate) fn into_kind(self) -> Boundary {
        self.kind
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Delimiter {
    #[allow(
        dead_code,
        reason = "protected pending-boundary vocabulary exercised by recovery/output proofs"
    )]
    Parenthesis,
    #[allow(
        dead_code,
        reason = "protected pending-boundary vocabulary exercised by recovery/output proofs"
    )]
    Bracket,
    #[allow(
        dead_code,
        reason = "protected pending-boundary vocabulary exercised by recovery/output proofs"
    )]
    Brace,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct LayoutEvidence {
    pub(crate) baseline: usize,
    pub(crate) indentation: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Boundary {
    #[allow(
        dead_code,
        reason = "protected pending-boundary vocabulary exercised by recovery/output proofs"
    )]
    Close(Delimiter),
    BorrowedClose(BorrowedTarget),
    #[allow(
        dead_code,
        reason = "protected pending-boundary vocabulary exercised by recovery/output proofs"
    )]
    Dedent(LayoutEvidence),
    Stop(StopKind),
    EofAfterTrivia,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum BorrowedTarget {
    #[allow(
        dead_code,
        reason = "protected pending-boundary vocabulary exercised by recovery/output proofs"
    )]
    Delimiter(Delimiter),
    YumarkFence(Box<crate::lexical::yumark::FenceCloseFacts>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum StopKind {
    #[allow(
        dead_code,
        reason = "protected pending-boundary vocabulary exercised by recovery/output proofs"
    )]
    Newline,
    #[allow(
        dead_code,
        reason = "protected pending-boundary vocabulary exercised by recovery/output proofs"
    )]
    RightParenthesis,
    #[allow(
        dead_code,
        reason = "protected pending-boundary vocabulary exercised by recovery/output proofs"
    )]
    RightBrace,
    YumarkFence(Box<crate::lexical::yumark::YumarkFenceTransition>),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ForeignKind {
    YmQuotePrefix,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ForeignSplit {
    offset: usize,
    length: usize,
    kind: ForeignKind,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum FragmentError {
    Empty,
    Overflow,
    OutOfOrder,
    Overlap,
    OutsidePhysicalText,
    InvalidTextBoundary,
    CrossesPartBoundary,
    PhysicalLengthMismatch,
    ForeignPartMismatch,
    InvalidForeignPlacement,
}

impl ForeignSplit {
    pub(crate) fn quote_prefix(offset: usize, length: usize) -> Self {
        Self {
            offset,
            length,
            kind: ForeignKind::YmQuotePrefix,
        }
    }
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) struct PendingFragments {
    physical: std::ops::Range<usize>,
    foreign: Box<[ForeignSplit]>,
}

impl PendingFragments {
    /// Lazily creates the scanner-local vector at the first accepted split.
    pub(crate) fn record(
        pending: &mut Option<Vec<ForeignSplit>>,
        split: ForeignSplit,
    ) -> Result<(), FragmentError> {
        if split.length == 0 {
            return Err(FragmentError::Empty);
        }
        let split_end = split
            .offset
            .checked_add(split.length)
            .ok_or(FragmentError::Overflow)?;
        if let Some(previous) = pending.as_ref().and_then(|splits| splits.last()) {
            if split.offset < previous.offset {
                return Err(FragmentError::OutOfOrder);
            }
            let previous_end = previous
                .offset
                .checked_add(previous.length)
                .ok_or(FragmentError::Overflow)?;
            if previous_end > split.offset {
                return Err(FragmentError::Overlap);
            }
        }
        debug_assert!(split_end > split.offset);
        pending.get_or_insert_with(Vec::new).push(split);
        Ok(())
    }

    /// Completes one item with one move and one boxed-slice conversion.
    pub(super) fn finish(
        pending: Option<Vec<ForeignSplit>>,
        physical_origin: usize,
        physical_length: usize,
    ) -> Result<Option<Self>, FragmentError> {
        let Some(foreign) = pending.filter(|foreign| !foreign.is_empty()) else {
            return Ok(None);
        };
        let physical_end = physical_origin
            .checked_add(physical_length)
            .ok_or(FragmentError::Overflow)?;
        let mut previous_offset = None;
        let mut previous_end = physical_origin;
        for split in &foreign {
            if split.length == 0 {
                return Err(FragmentError::Empty);
            }
            let split_end = split
                .offset
                .checked_add(split.length)
                .ok_or(FragmentError::Overflow)?;
            if previous_offset.is_some_and(|offset| split.offset < offset) {
                return Err(FragmentError::OutOfOrder);
            }
            if split.offset < previous_end {
                return Err(if split.offset < physical_origin {
                    FragmentError::OutsidePhysicalText
                } else {
                    FragmentError::Overlap
                });
            }
            if split_end > physical_end {
                return Err(FragmentError::OutsidePhysicalText);
            }
            previous_offset = Some(split.offset);
            previous_end = split_end;
        }
        Ok(Some(Self {
            physical: physical_origin..physical_end,
            foreign: foreign.into_boxed_slice(),
        }))
    }

    pub(super) fn visit_segments(
        &self,
        text: &str,
        mut visit: impl FnMut(&str, std::ops::Range<usize>),
    ) {
        assert_eq!(text.len(), self.physical.end - self.physical.start);
        let mut cursor = self.physical.start;
        for split in &self.foreign {
            if cursor < split.offset {
                visit(
                    &text[cursor - self.physical.start..split.offset - self.physical.start],
                    cursor..split.offset,
                );
            }
            let end = split.offset + split.length;
            visit(
                &text[split.offset - self.physical.start..end - self.physical.start],
                split.offset..end,
            );
            cursor = end;
        }
        if cursor < self.physical.end {
            visit(
                &text[cursor - self.physical.start..],
                cursor..self.physical.end,
            );
        }
    }
}

/// A scanned logical item owns every byte it retains.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct Item {
    physical_leading: Box<[Trivia]>,
    payload: Payload,
    fragments: Option<PendingFragments>,
    first_unemitted_leading: usize,
    unmatched_boundary: Option<PendingBoundary>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ItemExtent {
    physical: std::ops::Range<usize>,
    leading: std::ops::Range<usize>,
    remaining: std::ops::Range<usize>,
    payload: std::ops::Range<usize>,
}

pub(crate) struct PathSegmentRetryLeadingPrefix {
    end_part: usize,
    range: std::ops::Range<usize>,
}

pub(crate) struct CallArgumentRetryLeadingPrefix {
    end_part: usize,
    range: std::ops::Range<usize>,
}

impl PathSegmentRetryLeadingPrefix {
    pub(crate) fn range(&self) -> std::ops::Range<usize> {
        self.range.clone()
    }
}

impl CallArgumentRetryLeadingPrefix {
    pub(crate) fn range(&self) -> std::ops::Range<usize> {
        self.range.clone()
    }
}

impl ItemExtent {
    pub(crate) fn physical(&self) -> std::ops::Range<usize> {
        self.physical.clone()
    }

    #[cfg(test)]
    pub(crate) fn leading(&self) -> std::ops::Range<usize> {
        self.leading.clone()
    }

    pub(crate) fn remaining(&self) -> std::ops::Range<usize> {
        self.remaining.clone()
    }

    pub(crate) fn payload(&self) -> std::ops::Range<usize> {
        self.payload.clone()
    }

    pub(crate) fn recovery_range(&self) -> std::ops::Range<usize> {
        self.remaining.start..self.payload.end
    }
}

impl Item {
    pub(crate) fn plain(leading: LeadingTrivia, payload: Payload) -> Self {
        Self {
            physical_leading: leading.into_physical(),
            payload,
            fragments: None,
            first_unemitted_leading: 0,
            unmatched_boundary: None,
        }
    }

    pub(crate) fn finish(
        physical_leading: PhysicalLeadingTrivia,
        payload: Payload,
        pending_splits: Option<Vec<ForeignSplit>>,
        item_origin: usize,
    ) -> Result<Self, FragmentError> {
        let physical_leading = physical_leading.into_boxed();
        let physical_length = physical_leading
            .iter()
            .try_fold(0usize, |length, part| length.checked_add(part.text.len()))
            .and_then(|length| {
                length.checked_add(payload_text(&payload).map_or(0, |(_, text)| text.len()))
            })
            .ok_or(FragmentError::Overflow)?;
        let fragments = PendingFragments::finish(pending_splits, item_origin, physical_length)?;
        let item = Self {
            physical_leading,
            payload,
            fragments,
            first_unemitted_leading: 0,
            unmatched_boundary: None,
        };
        item.validate_fragments()?;
        Ok(item)
    }

    pub(crate) fn leading_view(&self) -> LeadingView<'_> {
        LeadingView {
            physical: &self.physical_leading,
            first_unemitted: self.first_unemitted_leading,
        }
    }

    pub(crate) fn payload_view(&self) -> PayloadView<'_> {
        PayloadView {
            payload: &self.payload,
            unmatched_boundary: self.unmatched_boundary.as_ref(),
        }
    }

    /// Hide the retained keyword only while an unmatched delimiter unwinds.
    /// The Item and its trivia are handed back intact; no token is rescanned.
    pub(crate) fn mark_unmatched_boundary(
        &mut self,
        baseline: Option<usize>,
        origin: usize,
        colon_head: bool,
    ) {
        let Some(baseline) = baseline else {
            return;
        };
        let Some(indentation) =
            crate::lexical::observation::indentation_after_newline(self.leading_view())
        else {
            return;
        };
        if indentation <= baseline
            && (colon_head
                || self
                    .payload_view()
                    .spelling()
                    .is_some_and(crate::lexical::lexer::is_recovery_statement_starter_word))
        {
            let at = self.extent(origin).recovery_range().start;
            self.unmatched_boundary = Some(PendingBoundary::new(
                at..at,
                Boundary::Dedent(LayoutEvidence {
                    baseline,
                    indentation,
                }),
            ));
        }
    }

    pub(crate) fn restore_unmatched_boundary(&mut self, baseline: Option<usize>) {
        if let Some(boundary) = &self.unmatched_boundary {
            let Boundary::Dedent(evidence) = boundary.kind() else {
                unreachable!()
            };
            if baseline.is_none_or(|baseline| evidence.indentation > baseline) {
                self.unmatched_boundary = None;
            }
        }
    }

    /// A statement separator may already have emitted the leading trivia.
    /// Operator selection needs the original gap, excluding quote prefixes.
    pub(super) fn had_leading_trivia(&self) -> bool {
        LeadingView {
            physical: &self.physical_leading,
            first_unemitted: 0,
        }
        .has_ordinary_trivia()
    }

    pub(super) fn promote_word_operator(&mut self, use_: OperatorUse, suffix: &str) {
        let Payload::Token(Token {
            kind: TokenKind::Identifier,
            text,
        }) = &mut self.payload
        else {
            unreachable!("only identifier heads can become word operators")
        };
        let mut text = String::from(std::mem::take(text));
        text.push_str(suffix);
        if let Some(fragments) = &mut self.fragments {
            fragments.physical.end += suffix.len();
        }
        self.payload = Payload::Operator(OperatorToken {
            text: text.into(),
            use_,
        });
    }

    pub(crate) fn promote_pattern_start(&mut self, token: Token) {
        debug_assert!(matches!(
            self.payload_view().spelling(),
            Some("." | ".." | "-" | "~")
        ));
        self.payload = Payload::Token(token);
    }

    /// Derives the recovery extent from the threaded successor coordinate and
    /// owned Item bytes. Fragment carrier coordinates are validation-only and
    /// are deliberately not consulted here.
    pub(crate) fn extent(&self, successor_origin: usize) -> ItemExtent {
        assert!(self.first_unemitted_leading <= self.physical_leading.len());
        let mut all_leading_bytes = 0usize;
        let mut emitted_leading_bytes = 0usize;
        for (index, part) in self.physical_leading.iter().enumerate() {
            all_leading_bytes = all_leading_bytes
                .checked_add(part.text.len())
                .expect("Item leading length overflow");
            if index < self.first_unemitted_leading {
                emitted_leading_bytes = emitted_leading_bytes
                    .checked_add(part.text.len())
                    .expect("emitted Item leading length overflow");
            }
        }
        let payload_bytes = payload_text(&self.payload).map_or(0, |(_, text)| text.len());
        let physical_bytes = all_leading_bytes
            .checked_add(payload_bytes)
            .expect("Item physical length overflow");
        let physical_start = successor_origin
            .checked_sub(physical_bytes)
            .expect("successor coordinate precedes the owned Item");
        let leading_end = physical_start
            .checked_add(all_leading_bytes)
            .expect("Item leading end overflow");
        let remaining_start = physical_start
            .checked_add(emitted_leading_bytes)
            .expect("Item remaining-leading start overflow");
        let payload_end = leading_end
            .checked_add(payload_bytes)
            .expect("Item payload end overflow");
        assert_eq!(payload_end, successor_origin);
        ItemExtent {
            physical: physical_start..successor_origin,
            leading: physical_start..leading_end,
            remaining: remaining_start..leading_end,
            payload: leading_end..payload_end,
        }
    }

    /// Validates the only leading prefix which a PathSegment Error may emit
    /// from an immediate retry Item. The returned cut is Item-local and does
    /// not expose physical trivia to grammar code.
    pub(crate) fn path_segment_retry_leading_prefix(
        &self,
        successor_origin: usize,
    ) -> Option<PathSegmentRetryLeadingPrefix> {
        if self.first_unemitted_leading != 0
            || self.fragments.is_some()
            || self.payload_text().is_none()
            || self.physical_leading.iter().any(|part| {
                matches!(
                    part.kind,
                    TriviaKind::Newline | TriviaKind::LineComment | TriviaKind::YmQuotePrefix
                ) || part.text.contains(['\r', '\n'])
            })
        {
            return None;
        }
        let end_part = self
            .physical_leading
            .iter()
            .take_while(|part| part.kind == TriviaKind::BlockComment)
            .count();
        if end_part == 0
            || self
                .physical_leading
                .get(end_part)
                .is_some_and(|part| part.kind != TriviaKind::Whitespace)
        {
            return None;
        }
        let extent = self.extent(successor_origin);
        let length = self.physical_leading[..end_part]
            .iter()
            .try_fold(0usize, |length, part| length.checked_add(part.text.len()))?;
        let end = extent.physical().start.checked_add(length)?;
        Some(PathSegmentRetryLeadingPrefix {
            end_part,
            range: extent.physical().start..end,
        })
    }

    pub(crate) fn emit_path_segment_retry_leading_prefix(
        &mut self,
        output: &mut dyn SyntaxOutput,
        prefix: PathSegmentRetryLeadingPrefix,
    ) {
        debug_assert_eq!(self.first_unemitted_leading, 0);
        self.emit_error_leading_prefix(output, prefix.end_part);
    }

    /// Validates the complete same-line leading prefix which a CallArgument
    /// Error may own before retrying this Item's Type-primary payload.
    pub(crate) fn call_argument_retry_leading_prefix(
        &self,
        successor_origin: usize,
    ) -> Option<CallArgumentRetryLeadingPrefix> {
        if self.first_unemitted_leading != 0
            || self.physical_leading.is_empty()
            || self.fragments.is_some()
            || self.payload_text().is_none()
            || self.physical_leading.iter().any(|part| {
                matches!(
                    part.kind,
                    TriviaKind::Newline | TriviaKind::LineComment | TriviaKind::YmQuotePrefix
                ) || part.text.contains(['\r', '\n'])
            })
        {
            return None;
        }
        let extent = self.extent(successor_origin);
        let range = extent.remaining();
        let payload = extent.payload();
        (!range.is_empty() && range.end == payload.start).then_some(
            CallArgumentRetryLeadingPrefix {
                end_part: self.physical_leading.len(),
                range,
            },
        )
    }

    pub(crate) fn emit_call_argument_retry_leading_prefix(
        &mut self,
        output: &mut dyn SyntaxOutput,
        prefix: CallArgumentRetryLeadingPrefix,
    ) {
        debug_assert_eq!(self.first_unemitted_leading, 0);
        debug_assert_eq!(prefix.end_part, self.physical_leading.len());
        self.emit_error_leading_prefix(output, prefix.end_part);
    }

    pub(crate) fn emit_all_remaining_leading(&mut self, output: &mut dyn SyntaxOutput) {
        assert!(!self.payload_view().is_boundary());
        self.emit_leading_range(output, self.physical_leading.len(), |_, _| {});
    }

    pub(crate) fn emit_leading_prefix_with(
        &mut self,
        output: &mut dyn SyntaxOutput,
        end_part: usize,
        before_part: impl FnMut(TriviaKind, &mut dyn SyntaxOutput),
    ) {
        assert!(!self.payload_view().is_boundary());
        self.emit_leading_range(output, end_part, before_part);
    }

    /// Supplies physical part-end coordinates while emitting one leading prefix.
    /// The extent and fragment cursor are initialized once for the whole prefix.
    pub(crate) fn emit_leading_prefix_with_coordinate(
        &mut self,
        output: &mut dyn SyntaxOutput,
        end_part: usize,
        successor_origin: usize,
        mut before_part: impl FnMut(TriviaKind, usize, &mut dyn SyntaxOutput),
    ) {
        assert!(!self.payload_view().is_boundary());
        assert!(end_part >= self.first_unemitted_leading);
        assert!(end_part <= self.physical_leading.len());
        let mut at = self.extent(successor_origin).remaining().start;
        let mut cursor = self.fragment_cursor();
        for index in self.first_unemitted_leading..end_part {
            let part = &self.physical_leading[index];
            at = at
                .checked_add(part.text.len())
                .expect("leading coordinate overflow");
            before_part(part.kind, at, output);
            emit_physical_text(
                output,
                self.fragments.as_ref(),
                &mut cursor,
                trivia_syntax_kind(part.kind),
                &part.text,
            );
            self.first_unemitted_leading = index + 1;
        }
    }

    pub(crate) fn emit_payload(self, output: &mut dyn SyntaxOutput, kind: SyntaxKind) {
        assert_eq!(self.first_unemitted_leading, self.physical_leading.len());
        let mut cursor = self.payload_fragment_cursor();
        self.emit_payload_with_cursor(output, kind, &mut cursor);
    }

    pub(crate) fn emit_remaining(
        mut self,
        output: &mut dyn SyntaxOutput,
        payload_kind: SyntaxKind,
    ) {
        assert!(payload_text(&self.payload).is_some());
        let mut cursor = self.fragment_cursor();
        self.emit_leading_range_with_cursor(
            output,
            self.physical_leading.len(),
            |_, _| {},
            &mut cursor,
        );
        self.emit_payload_with_cursor(output, payload_kind, &mut cursor);
    }

    pub(crate) fn emit_eof_leading(&mut self, output: &mut dyn SyntaxOutput) {
        assert!(self.payload_view().is_eof());
        self.emit_leading_range(output, self.physical_leading.len(), |_, _| {});
    }

    /// Emits every remaining physical fragment in one raw recovery Item.
    /// The ordinary fragment cursor still owns splitting and source order.
    pub(crate) fn emit_remaining_error(mut self, output: &mut dyn SyntaxOutput) {
        assert!(payload_text(&self.payload).is_some());
        let mut cursor = self.fragment_cursor();
        self.emit_error_leading_prefix_with_cursor(
            output,
            self.physical_leading.len(),
            &mut cursor,
        );
        self.emit_payload_with_cursor(output, SyntaxKind::Error, &mut cursor);
    }

    pub(crate) fn emit_error_eof_leading(&mut self, output: &mut dyn SyntaxOutput) {
        assert!(self.payload_view().is_eof());
        self.emit_error_leading_prefix(output, self.physical_leading.len());
    }

    fn emit_error_leading_prefix(&mut self, output: &mut dyn SyntaxOutput, end_part: usize) {
        let mut cursor = self.fragment_cursor();
        self.emit_error_leading_prefix_with_cursor(output, end_part, &mut cursor);
    }

    fn emit_error_leading_prefix_with_cursor(
        &mut self,
        output: &mut dyn SyntaxOutput,
        end_part: usize,
        cursor: &mut Option<FragmentCursor>,
    ) {
        assert!(!self.payload_view().is_boundary());
        assert!(end_part >= self.first_unemitted_leading);
        assert!(end_part <= self.physical_leading.len());
        for index in self.first_unemitted_leading..end_part {
            emit_physical_text(
                output,
                self.fragments.as_ref(),
                cursor,
                SyntaxKind::Error,
                &self.physical_leading[index].text,
            );
            self.first_unemitted_leading = index + 1;
        }
    }

    #[cfg(test)]
    pub(crate) fn emit_terminal_boundary(
        mut self,
        output: &mut dyn SyntaxOutput,
    ) -> PendingBoundary {
        assert_eq!(self.first_unemitted_leading, 0);
        assert!(self.payload_view().is_boundary());
        self.emit_leading_range_unchecked(output, self.physical_leading.len(), |_, _| {});
        match self.payload {
            Payload::Boundary(boundary) => boundary,
            Payload::Token(_) | Payload::Operator(_) | Payload::Eof => unreachable!(),
        }
    }

    fn emit_leading_range(
        &mut self,
        output: &mut dyn SyntaxOutput,
        end_part: usize,
        before_part: impl FnMut(TriviaKind, &mut dyn SyntaxOutput),
    ) {
        assert!(!self.payload_view().is_boundary());
        self.emit_leading_range_unchecked(output, end_part, before_part);
    }

    fn emit_leading_range_unchecked(
        &mut self,
        output: &mut dyn SyntaxOutput,
        end_part: usize,
        before_part: impl FnMut(TriviaKind, &mut dyn SyntaxOutput),
    ) {
        let mut cursor = self.fragment_cursor();
        self.emit_leading_range_with_cursor(output, end_part, before_part, &mut cursor);
    }

    fn emit_leading_range_with_cursor(
        &mut self,
        output: &mut dyn SyntaxOutput,
        end_part: usize,
        mut before_part: impl FnMut(TriviaKind, &mut dyn SyntaxOutput),
        cursor: &mut Option<FragmentCursor>,
    ) {
        assert!(end_part >= self.first_unemitted_leading);
        assert!(end_part <= self.physical_leading.len());
        for index in self.first_unemitted_leading..end_part {
            let part = &self.physical_leading[index];
            before_part(part.kind, output);
            emit_physical_text(
                output,
                self.fragments.as_ref(),
                cursor,
                trivia_syntax_kind(part.kind),
                &part.text,
            );
            self.first_unemitted_leading = index + 1;
        }
    }

    fn emit_payload_with_cursor(
        &self,
        output: &mut dyn SyntaxOutput,
        kind: SyntaxKind,
        cursor: &mut Option<FragmentCursor>,
    ) {
        let (_, text) = payload_text(&self.payload).expect("a lexical Item has payload text");
        emit_physical_text(output, self.fragments.as_ref(), cursor, kind, text);
    }

    fn fragment_cursor(&self) -> Option<FragmentCursor> {
        let fragments = self.fragments.as_ref()?;
        let physical_start = fragments.physical.start
            + self.physical_leading[..self.first_unemitted_leading]
                .iter()
                .map(|part| part.text.len())
                .sum::<usize>();
        let mut split_index = 0;
        while fragments
            .foreign
            .get(split_index)
            .is_some_and(|split| split.offset < physical_start)
        {
            split_index += 1;
        }
        Some(FragmentCursor {
            physical_start,
            split_index,
        })
    }

    /// Locates the payload directly from the immutable carrier end. This is
    /// called once after leading is exhausted, so its one binary search is
    /// `O(log splits)` and never re-traverses leading metadata.
    fn payload_fragment_cursor(&self) -> Option<FragmentCursor> {
        let fragments = self.fragments.as_ref()?;
        let (_, text) = payload_text(&self.payload).expect("a lexical Item has payload text");
        let physical_start = fragments
            .physical
            .end
            .checked_sub(text.len())
            .expect("validated Item payload lies inside its physical carrier");
        let split_index = fragments
            .foreign
            .partition_point(|split| split.offset < physical_start);
        Some(FragmentCursor {
            physical_start,
            split_index,
        })
    }

    fn validate_fragments(&self) -> Result<(), FragmentError> {
        let total = self
            .constituent_texts()
            .try_fold(0usize, |length, (_, text)| length.checked_add(text.len()))
            .ok_or(FragmentError::Overflow)?;
        let Some(fragments) = &self.fragments else {
            return if self
                .physical_leading
                .iter()
                .any(|part| part.kind == TriviaKind::YmQuotePrefix)
            {
                Err(FragmentError::ForeignPartMismatch)
            } else {
                Ok(())
            };
        };
        if fragments.physical.end - fragments.physical.start != total {
            return Err(FragmentError::PhysicalLengthMismatch);
        }

        let mut part_start = fragments.physical.start;
        let mut split_index = 0;
        for (part_kind, text) in self.constituent_texts() {
            let part_end = part_start
                .checked_add(text.len())
                .ok_or(FragmentError::Overflow)?;
            let first_split = split_index;
            while let Some(split) = fragments.foreign.get(split_index)
                && split.offset < part_end
            {
                let split_end = split
                    .offset
                    .checked_add(split.length)
                    .ok_or(FragmentError::Overflow)?;
                if split.offset < part_start || split_end > part_end {
                    return Err(FragmentError::CrossesPartBoundary);
                }
                let start = split.offset - part_start;
                let end = split_end - part_start;
                if !text.is_char_boundary(start) || !text.is_char_boundary(end) {
                    return Err(FragmentError::InvalidTextBoundary);
                }
                split_index += 1;
            }
            if let ItemTextPart::LeadingTrivia(index) = part_kind {
                let matching = &fragments.foreign[first_split..split_index];
                match self.physical_leading[index].kind {
                    TriviaKind::YmQuotePrefix => {
                        if matching.len() != 1
                            || matching[0].kind != ForeignKind::YmQuotePrefix
                            || matching[0].offset != part_start
                            || matching[0].length != text.len()
                        {
                            return Err(FragmentError::ForeignPartMismatch);
                        }
                    }
                    TriviaKind::BlockComment => {}
                    TriviaKind::Whitespace | TriviaKind::Newline | TriviaKind::LineComment => {
                        if !matching.is_empty() {
                            return Err(FragmentError::InvalidForeignPlacement);
                        }
                    }
                }
            }
            part_start = part_end;
        }
        if split_index != fragments.foreign.len() {
            return Err(FragmentError::OutsidePhysicalText);
        }
        Ok(())
    }

    fn constituent_texts(&self) -> impl Iterator<Item = (ItemTextPart, &str)> {
        self.physical_leading
            .iter()
            .enumerate()
            .map(|(index, trivia)| (ItemTextPart::LeadingTrivia(index), &*trivia.text))
            .chain(self.payload_text())
    }

    fn payload_text(&self) -> Option<(ItemTextPart, &str)> {
        payload_text(&self.payload)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ItemTextPart {
    LeadingTrivia(usize),
    PayloadToken,
    PayloadOperator,
}

fn payload_text(payload: &Payload) -> Option<(ItemTextPart, &str)> {
    match payload {
        Payload::Token(token) => Some((ItemTextPart::PayloadToken, &token.text)),
        Payload::Operator(operator) => Some((ItemTextPart::PayloadOperator, &operator.text)),
        Payload::Boundary(_) | Payload::Eof => None,
    }
}

fn trivia_syntax_kind(kind: TriviaKind) -> SyntaxKind {
    match kind {
        TriviaKind::Whitespace => SyntaxKind::Whitespace,
        TriviaKind::Newline => SyntaxKind::Newline,
        TriviaKind::LineComment => SyntaxKind::LineComment,
        TriviaKind::BlockComment => SyntaxKind::BlockComment,
        TriviaKind::YmQuotePrefix => SyntaxKind::YmQuotePrefix,
    }
}

struct FragmentCursor {
    physical_start: usize,
    split_index: usize,
}

fn emit_physical_text(
    output: &mut dyn SyntaxOutput,
    fragments: Option<&PendingFragments>,
    cursor: &mut Option<FragmentCursor>,
    ordinary: SyntaxKind,
    text: &str,
) {
    let Some(fragments) = fragments else {
        debug_assert!(cursor.is_none());
        output.token(ordinary.into(), text);
        return;
    };
    let cursor = cursor
        .as_mut()
        .expect("fragmented Item emission has one operation-local cursor");
    let part_start = cursor.physical_start;
    let part_end = part_start + text.len();
    let first_split = cursor.split_index;
    while fragments
        .foreign
        .get(cursor.split_index)
        .is_some_and(|split| split.offset < part_end)
    {
        cursor.split_index += 1;
    }
    emit_fragmented_part(
        output,
        ordinary,
        part_start,
        text,
        &fragments.foreign[first_split..cursor.split_index],
    );
    cursor.physical_start = part_end;
}

fn emit_fragmented_part(
    output: &mut dyn SyntaxOutput,
    ordinary: SyntaxKind,
    physical_start: usize,
    text: &str,
    foreign: &[ForeignSplit],
) {
    let mut cursor = 0;
    for split in foreign {
        let start = split.offset - physical_start;
        let end = start + split.length;
        if cursor < start {
            output.token(ordinary.into(), &text[cursor..start]);
        }
        let kind = match (ordinary, split.kind) {
            (SyntaxKind::Error, _) => SyntaxKind::Error,
            (_, ForeignKind::YmQuotePrefix) => SyntaxKind::YmQuotePrefix,
        };
        output.token(kind.into(), &text[start..end]);
        cursor = end;
    }
    if cursor < text.len() {
        output.token(ordinary.into(), &text[cursor..]);
    }
}
