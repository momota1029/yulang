//! Keep one right-aligned marker beside the first line of each item.
//! Paragraph text and all byte-based links retain their original offsets.
use super::{Error, KrillaGlyph, Paragraph, Shaper};

/// An AMS list has a prescribed margin and label separation. The body
/// measure also applies to continuations (including equations) without
/// a marker. Vertical skips are in thousandths of a PDF point.
#[derive(Clone, Copy, PartialEq)]
pub(super) struct Article {
    pub face: usize,
    pub size: f32,
    pub left: f32,
    pub before: (u64, u64),
    pub after: (u64, u64),
    pub last: bool,
}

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
    pub face: usize,
    pub size: f32,
    pub left: f32,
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
    shapers: &[Shaper<'_, '_>],
    scale: f32,
    size: f32,
    budget: &mut usize,
) -> Result<Vec<Option<Box<Marker<'a>>>>, Error> {
    let face = &shapers[0];
    let mut groups: Vec<Group> = Vec::new();
    let mut levels = Vec::new();
    let mut marks = Vec::new();
    let em = face.face.units_per_em() as u32;
    let gap = em.div_ceil(2);
    let mut resolved = Vec::new();
    for (i, p) in paragraphs.iter().enumerate() {
        let Some(item) = &p.item else {
            levels.clear();
            continue;
        };
        *budget = budget
            .checked_sub(item.text.chars().count())
            .ok_or(crate::typeset::Error::PieceLimit)?;
        if let Some(list) = &p.article_list {
            levels.clear();
            let face = shapers
                .get(list.face)
                .filter(|s| item.text.chars().all(|c| s.face.glyph_index(c).is_some()))
                .map_or(0, |_| list.face);
            let shaper = &shapers[face];
            let (mut glyphs, advance) = if item.text.is_empty() {
                (Vec::new(), 0)
            } else {
                shaper.label(&item.text)?
            };
            let em = super::latin::running(&mut glyphs, &item.text, face, 10, false, p.lmodern)
                .unwrap_or_else(|| advance as f32 / shaper.face.units_per_em() as f32);
            // A wide Roman numeral can extend slightly into the margin.
            let left = (list.left - 5. * (72. / 72.27) - em * list.size) / scale;
            resolved.resize_with(paragraphs.len(), || None);
            resolved[i] = Some(Box::new(Marker {
                text: &item.text,
                glyphs,
                face,
                size: list.size,
                left,
                inset: 0,
            }));
            continue;
        }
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
        let (glyphs, advance) = if item.text.is_empty() {
            (Vec::new(), 0)
        } else {
            face.label(&item.text)?
        };
        let width = u32::try_from(advance).map_err(|_| Error::Overflow)?;
        groups[group].width = groups[group].width.max(width);
        marks.push((i, group, item.text.as_str(), glyphs, width));
    }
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
            face: 0,
            size,
            left: (inset - gap - width) as f32,
            inset,
        }));
    }
    Ok(resolved)
}
