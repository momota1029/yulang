//! A transient spelling belongs to one immutable proof. The program,
//! citations and canonical PDF are never replaced by this view.
use super::super::spelling::Reveal;
use super::*;

pub(super) struct Captured {
    pub(super) commands: String,
    pub(super) source: Arc<str>,
    pub(super) files: Vec<SourceFile>,
}

#[cfg_attr(target_arch = "wasm32", wasm_bindgen)]
impl Preview {
    /// UTF-16 offsets in the original textarea. Unsupported output falls
    /// back to the isolated editor without publishing a partial view.
    pub fn reveal(&mut self, proof: &Proof, file: &str, start: usize, end: usize) -> Option<Proof> {
        self.reveal_as(proof, file, start, end, None)
    }

    /// Replace a checked source scope by its current (possibly invalid)
    /// spelling. The original commands still supply labels and counters.
    pub fn reveal_as(
        &mut self,
        proof: &Proof,
        file: &str,
        start: usize,
        end: usize,
        text: Option<String>,
    ) -> Option<Proof> {
        let saved = proof.captured.as_ref()?;
        if proof.entry != self.entry || !Rc::ptr_eq(&self.tables, &proof.edition.tables) {
            return None;
        }
        let (original, child) = if file == self.entry {
            (saved.source.as_ref(), None)
        } else {
            let mut matches = saved
                .files
                .iter()
                .enumerate()
                .filter(|(_, f)| f.as_os_str() == file);
            let (index, source) = matches.next()?;
            if matches.next().is_some() {
                return None;
            }
            (source.text(), Some(index + 1))
        };
        let len = end.checked_sub(start)?;
        let start = byte_offset(original, start)?;
        let end = start + byte_offset(&original[start..], len)?;
        let target = Reveal {
            file: file.into(),
            start,
            end,
        };
        let raw = original.get(start..end)?;
        if !raw.starts_with(['\\', '$', '[', '#'])
            || !proof.entries.iter().any(|e| {
                e.kind == "embedding"
                    && e.source == (start..end)
                    && e.file().unwrap_or_else(|| Path::new(&self.entry)) == Path::new(file)
            })
        {
            return None;
        }
        let mut render = |commands: &str, edit: Option<origins::Spelling<'_>>| {
            Layout {
                entry: &self.entry,
                fonts: &self.fonts,
                tables: &self.tables,
                lines: &mut self.lines,
            }
            .typeset(Input {
                edit,
                commands,
                source: &saved.source,
                files: &saved.files,
                texts: proof.edition.texts.clone(),
                boxes: &NoExecution,
                reused: true,
                columns: 0,
                compile: 0.,
                execute: 0.,
                ran: now(),
                #[cfg(not(target_arch = "wasm32"))]
                panels: PanelPass::Transient,
            })
            .ok()
        };
        if text.is_none()
            && !raw.starts_with("$$")
            && let Some(view) = target.project(proof, original, &saved.commands, child, |cmd| {
                render(cmd, None)
            })
        {
            return Some(view);
        }
        let edit = origins::Spelling {
            file: child.map(|_| Path::new(file)),
            span: start..end,
            text: text.as_deref().unwrap_or(raw),
            display: raw.starts_with("$$"),
        };
        render(&saved.commands, Some(edit))
    }
}

fn byte_offset(text: &str, mut units: usize) -> Option<usize> {
    for (byte, ch) in text.char_indices() {
        if units == 0 {
            return Some(byte);
        }
        units = units.checked_sub(ch.len_utf16())?;
    }
    (units == 0).then_some(text.len())
}

// A layout query must not execute code in a different revision.
struct NoExecution;
impl Evaluate for NoExecution {
    fn evaluate(
        &self,
        _: usize,
        _: &mut yu_core::typeset::deferred::Ask<'_>,
    ) -> Result<String, String> {
        Err("spelling needs a deferred computation".into())
    }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests;
