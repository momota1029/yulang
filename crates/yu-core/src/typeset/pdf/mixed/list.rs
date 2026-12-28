//! Keep one right-aligned marker beside the first line of each item.
//! Paragraph text and all byte-based links retain their original offsets.
use super::{Error, KrillaGlyph, Paragraph, Shaper};

#[derive(Clone, PartialEq)]
pub(super) struct Item {
    depth: usize,
    new_group: bool,
    pub(super) text: String,
}

impl Paragraph {
    /// Start a sibling group at a new depth, after a separator, or when
    /// switching between bullets and numbers. Labels use the base body face.
    /// An empty label reserves the margin for a description item.
    pub fn list_item(&mut self, depth: usize, new_group: bool, text: String) {
        self.item = Some(Box::new(Item {
            depth,
            new_group,
            text,
        }));
        self.block.indent = 0;
    }
}

pub(super) struct Marker<'a> {
    pub text: &'a str,
    pub glyphs: Vec<KrillaGlyph>,
    pub left: u32,
    pub inset: u32,
}

struct Group {
    parent: Option<usize>,
    width: u32,
}

/// Collect the widest label in each sibling group before wrapping. Parents
/// precede children, so one forward sweep resolves every nested inset, even
/// when a later, wider number moves an entire earlier subtree.
pub(super) fn measure<'a>(
    paragraphs: &'a [Paragraph],
    face: &Shaper<'_, '_>,
    budget: &mut usize,
) -> Result<Vec<Option<Box<Marker<'a>>>>, Error> {
    let mut groups: Vec<Group> = Vec::new();
    let mut levels = Vec::new();
    let mut marks = Vec::new();
    let em = face.face.units_per_em() as u32;
    let gap = em.div_ceil(2);
    for (i, p) in paragraphs.iter().enumerate() {
        let Some(item) = &p.item else {
            levels.clear();
            continue;
        };
        if item.depth > levels.len() {
            return Err(Error::Furniture(format!(
                "paragraph {}: invalid list item",
                i + 1
            )));
        }
        if item.new_group {
            levels.truncate(item.depth);
            let parent = levels.last().copied();
            levels.push(groups.len());
            groups.push(Group { parent, width: em });
        } else {
            levels.truncate(item.depth + 1);
        }
        let group = *levels.get(item.depth).ok_or(Error::Geometry)?;
        *budget = budget
            .checked_sub(item.text.chars().count())
            .ok_or(crate::typeset::Error::PieceLimit)?;
        let (glyphs, advance) = if item.text.is_empty() {
            (Vec::new(), 0)
        } else {
            face.label(&item.text)?
        };
        let width = u32::try_from(advance).map_err(|_| Error::Overflow)?;
        groups[group].width = groups[group].width.max(width);
        marks.push((i, group, item.text.as_str(), glyphs, width));
    }
    let mut resolved = Vec::new();
    if marks.is_empty() {
        return Ok(resolved);
    }
    for i in 0..groups.len() {
        let parent = groups[i].parent.map_or(0, |j| groups[j].width);
        groups[i].width = groups[i]
            .width
            .checked_add(gap)
            .and_then(|w| w.checked_add(parent))
            .ok_or(Error::Overflow)?;
    }
    resolved.resize_with(paragraphs.len(), || None);
    for (i, group, text, glyphs, width) in marks {
        let inset = groups[group].width;
        resolved[i] = Some(Box::new(Marker {
            text,
            glyphs,
            left: inset - gap - width,
            inset,
        }));
    }
    Ok(resolved)
}
