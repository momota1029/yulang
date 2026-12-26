//! The checked, lossless tree is the editor buffer after a range edit.
//! Flatten it only if parsing cannot be localized or the client switches
//! back to whole-source comparison.
use super::*;
use std::ops::Range;

#[derive(Debug, PartialEq, Eq)]
pub enum EditError {
    NoSnapshot,
    InvalidRange,
    TooLarge,
    Compile(Diagnostic),
}

impl Incremental {
    /// Compare a whole-source request to the checked image without
    /// serializing a tree that has only received range edits.
    pub fn matches_source(&self, source: &str) -> bool {
        self.previous
            .surface
            .as_ref()
            .is_some_and(|(text, surface)| match text {
                Some(t) => t.as_ref() == source,
                None => surface.root.text() == source,
            })
    }

    /// Replace a half-open UTF-8 byte range of the last successful source.
    /// All errors leave that base intact, including ordinary diagnostics.
    pub fn inspect_edit(
        &mut self,
        range: Range<usize>,
        insert: &str,
    ) -> Result<(Script, Types), EditError> {
        let (text, surface) = self
            .previous
            .surface
            .as_ref()
            .ok_or(EditError::NoSnapshot)?;
        let len = usize::from(surface.root.text_range().end());
        if range.start > range.end || range.end > len {
            return Err(EditError::InvalidRange);
        }
        (len - range.len())
            .checked_add(insert.len())
            .and_then(|n| u32::try_from(n).ok())
            .ok_or(EditError::TooLarge)?;
        if let Some(update) = surface
            .splice(range.clone(), insert)
            .or_else(|| self.previous.declaration(surface, range.clone(), insert))
        {
            return self
                .compile(None, Some(update), true, true)
                .map_err(EditError::Compile);
        }
        let mut source = match text {
            Some(s) => s.to_string(),
            None => surface.root.text().to_string(),
        };
        if source.get(range.clone()).is_none() {
            return Err(EditError::InvalidRange);
        }
        source.replace_range(range, insert);
        self.compile(Some(source.into()), None, true, true)
            .map_err(EditError::Compile)
    }
}
