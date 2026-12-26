//! Reconstruct a full draft from the last request sent on this worker.
//! The display may lag behind, so output is always relative to the
//! initial page. The image cache is independent of both.
use super::super::svg::paper::Last;
use super::{Arc, Palette, Program, Seed};
use yu_core::typeset::html::Page;

pub(crate) struct Reader {
    program: Program,
    values: Vec<Arc<str>>,
    palette: Option<Palette>,
    last: Last,
    base: Page,
    strip: bool,
}

impl Reader {
    pub(crate) fn open(json: &str) -> Result<(Self, String), String> {
        let Seed {
            source,
            inputs,
            strip,
            palette,
        } = serde_json::from_str(json).map_err(|e| e.to_string())?;
        let (program, values) = Program::check(source, inputs)?;
        let mut last = Last::default();
        let html = render(&program, &values, true, &palette, &mut last)?;
        let base = Page::parse(&html)?;
        Ok((
            Self {
                program,
                values,
                palette,
                last,
                base,
                strip,
            },
            html,
        ))
    }

    pub(crate) fn dispatch(
        &mut self,
        fields: Vec<Option<Arc<str>>>,
    ) -> Result<Vec<(usize, String)>, String> {
        if fields.len() != self.values.len() {
            return Err("Expected one slot per input.".into());
        }
        // Commit the *draft* even when rendering fails. The next message
        // can omit any unchanged field, including one that was invalid.
        for (value, update) in self.values.iter_mut().zip(fields) {
            if let Some(new) = update {
                *value = new;
            }
        }
        let html = render(
            &self.program,
            &self.values,
            false,
            &self.palette,
            &mut self.last,
        )?;
        let mut page = Page::parse(&html)?;
        if !self.base.same_layout(&page, true) {
            return Err("段落の構成が変わるため、この入力を紙面に反映できません。".into());
        }
        let mut changed = Vec::new();
        for (i, cell) in page.cells.drain(..).enumerate() {
            if cell != self.base.cells[i] {
                changed.push((
                    i,
                    if self.strip {
                        Page::without_source(cell)
                    } else {
                        cell
                    },
                ));
            }
        }
        Ok(changed)
    }
}

fn render(
    program: &Program,
    values: &[Arc<str>],
    initial: bool,
    palette: &Option<Palette>,
    last: &mut Last,
) -> Result<String, String> {
    program.render(values, initial, |cells| {
        if cells.is_empty() {
            return Ok(Vec::new());
        }
        last.update(
            palette.as_ref().ok_or("数式の追加には再出力が必要です。")?,
            cells,
        )
    })
}
