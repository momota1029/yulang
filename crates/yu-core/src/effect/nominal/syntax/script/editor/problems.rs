//! Present the parser's ordered diagnostics for one editor revision.
//! A missing token has an insertion point, not an adjacent token's range.
use super::{Analysis, Diagnostic, Problem, syntax};
use yu_syntax::{ExpectedSyntax, SyntaxDiagnostic, SyntaxDiagnosticCause};

impl Analysis {
    pub(super) fn report(&mut self, error: Diagnostic) {
        let file = error
            .source
            .as_ref()
            .and_then(|child| self.files.iter().position(|f| f.path == **child))
            .unwrap_or(0);
        // An unfinished name can be provisionally read as a new
        // structural field. Do not offer its rejected type as a hover.
        self.files[file]
            .selections
            .retain(|offset, _| !error.range.contains(offset));
        let problems = &mut self.files[file].problems;
        // A parse failure already populated the file. Its first diagnostic
        // also travels through the linker to stop lowering this revision.
        if !problems.is_empty() {
            return;
        }
        problems.push(Problem::from_diagnostic(error));
    }
}

impl Problem {
    fn from_diagnostic(error: Diagnostic) -> Self {
        let mut message = error.summary();
        if let Some(hint) = error.unsupported_hint() {
            message.push('\n');
            message.push_str(&hint);
        }
        if let Some(origins) = error.origins {
            message.push_str(&format!(
                " (expected {}, got {})",
                origins.expected.ty, origins.actual.ty
            ));
        }
        Self {
            range: error.range,
            message,
        }
    }
}

pub(super) fn describe(issue: &SyntaxDiagnostic, text: &str) -> Problem {
    let message = match issue.cause() {
        SyntaxDiagnosticCause::UnknownInfix(_) | SyntaxDiagnosticCause::CyclicInfixReference(_) => {
            return Problem::from_diagnostic(syntax::syntax_issue_error(issue, text));
        }
        SyntaxDiagnosticCause::ConflictingOperatorFixity(c) => {
            format!("conflicting operator fixity for `{}`", c.spelling())
        }
        SyntaxDiagnosticCause::Structural(s) if s.missing_indented_body().is_some() => {
            return Problem::from_diagnostic(syntax::syntax_issue_error(issue, text));
        }
        SyntaxDiagnosticCause::Structural(s) => {
            if let Some(item) = s
                .expectations()
                .zip(s.primary_expectation())
                .and_then(|(items, i)| items.get(i))
            {
                format!("expected {}", expected(*item))
            } else if let Some(message) = s.message() {
                message.into()
            } else if issue.primary().is_empty() {
                "incomplete syntax".into()
            } else {
                "unexpected syntax".into()
            }
        }
    };
    Problem {
        range: issue.primary().clone(),
        message,
    }
}

fn expected(item: ExpectedSyntax) -> &'static str {
    use ExpectedSyntax::*;
    match item {
        Expression => "an expression",
        DelimitedSequenceSeparator => "a separator",
        OpeningBrace => "`{`",
        Arrow => "an arrow",
        ClosingParenthesis => "`)`",
        ClosingBracket => "`]`",
        ClosingBrace => "`}`",
        Identifier => "an identifier",
        Pattern => "a pattern",
        TypeExpression => "a type",
        Statement => "a statement",
        YumarkDocument => "a Yumark document",
        CommandArgument => "a command argument",
        Condition => "a condition",
        BodyIntroducer => "the start of a body",
        Destination => "a destination",
        ClosingDelimiter => "a closing delimiter",
        SectionClose => "the end of a section",
        QuoteForm => "a quoted form",
        Terminator => "a terminator",
    }
}
