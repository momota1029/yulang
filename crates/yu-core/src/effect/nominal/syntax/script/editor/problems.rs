//! Present the parser's ordered diagnostics for one editor revision.
//! A missing token has an insertion point, not an adjacent token's range.
use super::{Analysis, Diagnostic, Problem, syntax};
use yu_syntax::SyntaxDiagnostic;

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
        if let Some(message) = error.syntax_hint() {
            return Self {
                range: error.range,
                message,
            };
        }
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
    Problem::from_diagnostic(syntax::syntax_issue_error(issue, text))
}
