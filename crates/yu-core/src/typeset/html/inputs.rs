//! Native math_pdf → paper protocol. Only complete, pre-rendered fragments
//! cross this boundary. A null variant reuses the initial DOM node.
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize)]
pub struct Publication {
    pub html: String,
    pub controls: Controls,
}

#[derive(Default, Serialize, Deserialize)]
pub struct Controls {
    pub axes: Vec<Axis>,
    pub slots: Vec<Slot>,
    /// Author links, checked and reordered to match the axes by math_pdf.
    /// An older renderer can omit these delivery hints.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub examples: Vec<Vec<i32>>,
}

/// Parents precede children. Each range is inclusive.
#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Axis {
    pub key: String,
    pub label: String,
    pub low: i32,
    pub high: i32,
    pub initial: i32,
    pub parent: Option<usize>,
}

#[derive(Serialize, Deserialize)]
pub struct Slot {
    pub choice: Choice,
    pub variants: Vec<Option<String>>,
}

/// An index into variants, or [axis, first value, branches in value order].
#[derive(Serialize, Deserialize)]
#[serde(untagged)]
pub enum Choice {
    Leaf(usize),
    Read(usize, i32, Vec<Choice>),
}

impl Choice {
    pub fn select(&self, value: impl Fn(usize) -> i32) -> Option<usize> {
        let mut current = self;
        loop {
            match current {
                Self::Leaf(i) => return Some(*i),
                Self::Read(i, lo, children) => {
                    let n = value(*i).checked_sub(*lo)?;
                    current = children.get(usize::try_from(n).ok()?)?;
                }
            }
        }
    }
}
