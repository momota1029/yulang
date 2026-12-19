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
        target.project(proof, original, &saved.commands, child, |commands| {
            Layout {
                entry: &self.entry,
                fonts: &self.fonts,
                tables: &self.tables,
                lines: &mut self.lines,
            }
            .typeset(Input {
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
        })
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
