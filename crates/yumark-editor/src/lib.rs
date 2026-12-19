//! Immediate editing over a typeset page. No compiler, font or GUI is required.
//! Adapted from fuzukue a7c68dbdf, under the MIT license in LICENSE-MIT.
#![forbid(unsafe_code)]

pub mod motion;
pub mod protocol;
mod reflow;

pub use motion::hit;
pub use reflow::{project, project_with};
use serde::{Deserialize, Serialize};
use std::ops::Range;

/// One accepted page. Supply sites in layout order, including the origins of
/// nested commands. All byte ranges in the sites refer to this exact source.
#[derive(Clone, Copy, Debug)]
pub struct Page<'a> {
    pub source: &'a str,
    pub sites: &'a [Site],
    pub area: &'a Area,
    /// Physical page numbers are zero-based.
    pub index: usize,
    /// Last physical page of this slide, or `index` for an ordinary page.
    pub final_step: usize,
    pub width_pt: f32,
    pub height_pt: f32,
}

/// A temporary replacement for part of the page. Use the original page as
/// the source for every Copy operation, even after clearing the destination.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Projection {
    /// Replacement ranges for rebasing sites outside this page. Both include
    /// the full shaped cluster if the insertion split a ligature.
    pub removed: Range<usize>,
    pub inserted: Range<usize>,
    pub source: String,
    pub sites: Vec<Site>,
    pub ops: Vec<Op>,
    /// Vertical movement of subsequent content, as a fraction of page height.
    pub shift: f32,
}

/// Coordinates in fractions of the page, with the origin at top left.
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub struct Rect {
    pub left: f32,
    pub top: f32,
    pub right: f32,
    pub bottom: f32,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Op {
    Clear(Rect),
    Copy { from: Rect, left: f32, top: f32 },
    Text { rect: Rect, text: String },
}

/// One selectable cluster or command. The range is half-open in UTF-8 bytes.
/// Coordinates use the same units as [Rect].
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Site {
    pub range: Range<usize>,
    pub kind: Kind,
    pub paragraph: usize,
    pub row: usize,
    pub left: f32,
    pub right: f32,
    pub top: f32,
    pub bottom: f32,
}

impl Site {
    fn same_cluster(&self, other: &Self) -> bool {
        self.row == other.row
            && self.paragraph == other.paragraph
            && self.left == other.left
            && self.right == other.right
            && self.top == other.top
            && self.bottom == other.bottom
    }

    fn priority(&self) -> (bool, usize) {
        (self.kind == Kind::Embedding, self.range.len())
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Kind {
    Literal,
    Spelling,
    Embedding,
}

/// Physical dimensions in points, including alternating page margins.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Area<P = Panel> {
    pub left: [f32; 2],
    pub width: f32,
    pub bottom: f32,
    pub em: f32,
    pub leading: f32,
    pub columns_at: Option<usize>,
    pub gutter: f32,
    pub wide: Vec<usize>,
    #[serde(default = "Vec::new")]
    pub panels: Vec<P>,
}

/// A fixed rectangle in points. Owns paragraphs in `first..end`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Panel {
    pub page: usize,
    pub first: usize,
    pub end: usize,
    pub x: u32,
    pub y: u32,
    pub width: u32,
    pub height: u32,
    pub wrap: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source: Option<PanelSource>,
}

/// Unmodified engine metadata. These offsets refer to the normalized
/// manuscript and must be mapped to editor bytes before editing.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PanelSource {
    pub command: Range<usize>,
    pub x: Option<Range<usize>>,
    pub y: Option<Range<usize>>,
}

impl PanelSource {
    pub fn movable(&self) -> bool {
        self.x.is_some() && self.y.is_some()
    }
}
