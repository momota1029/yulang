//! An inline note's spans go through the same text, formula, link and
//! source mapping paths as its owner. The paragraph is attached to the
//! actual line of the marker after wrapping.
use super::{Paragraph, Spacing};
use yu_core::typeset::pdf::mixed::footnotes::Style;

pub(super) struct Pending {
    owner: Paragraph,
    count: usize,
    pub(super) style: Style,
    pub(super) title: bool,
}

impl Pending {
    pub(super) fn start(
        paragraphs: &mut [Paragraph],
        mark: &str,
        destination: usize,
        spacing: Spacing,
        ink: [u8; 3],
        roman: bool,
        style: Style,
        layout: &yu_core::typeset::pdf::mixed::japanese::Layout,
        title_notes: usize,
    ) -> Result<Self, &'static str> {
        let count = paragraphs.len();
        let owner = paragraphs.last_mut().ok_or("missing note owner")?;
        let mut note = Paragraph::default();
        note.spacing = spacing;
        note.bottom_at = Some((count - 1, owner.byte_len()));
        note.set_ink(ink);
        owner.set_ink(ink);
        if mark == "thanks" {
            note.block.before = 6;
            if !roman || !layout.title_note(count - 1, title_notes, owner, &mut note, destination) {
                owner.reference("＊", 0, Some(8.), destination);
                note.styled_text("＊ ", 0, Some(8.));
            }
        } else {
            let n = mark
                .parse::<std::num::NonZeroU32>()
                .map_err(|_| "invalid footnote number")?;
            style.mark(owner, &mut note, n, destination, roman);
        }
        Ok(Self {
            owner: std::mem::replace(owner, note),
            count,
            style,
            title: mark == "thanks",
        })
    }

    pub(super) fn end(&self) -> usize {
        self.owner.byte_len()
    }

    pub(super) fn close(self, paragraphs: &mut [Paragraph]) -> Result<Paragraph, &'static str> {
        if paragraphs.len() != self.count {
            return Err("footnote must be inline");
        }
        Ok(std::mem::replace(
            &mut paragraphs[self.count - 1],
            self.owner,
        ))
    }
}
