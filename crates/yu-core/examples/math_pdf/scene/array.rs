//! Array geometry shared by the two editable output formats. Only
//! column codes, vertical rules and checked fixed-point lengths are accepted.
use yu_syntax::yumark_array::{Gap, columns};

pub(crate) fn row_gap(data: &str) -> Option<Gap> {
    let (number, unit) = data.split_once(' ')?;
    let gap = Gap::checked(number.parse().ok()?, unit.parse().ok()?)?;
    (gap.value != 0 && format!("{} {}", gap.value, gap.unit) == data).then_some(gap)
}

pub(crate) fn horizontal_space(data: &str, width: &str) -> Option<Gap> {
    let gap = Gap::parse_horizontal(width)?;
    (gap.length(true) == width && format!("{} {}", gap.value, gap.unit) == data).then_some(gap)
}

#[derive(Debug)]
pub(crate) struct Array<'a> {
    pub spec: &'a str,
    pub columns: usize,
    pub edges: Vec<(Gap, bool)>,
}

impl<'a> Array<'a> {
    pub fn read(data: &'a str) -> Option<Self> {
        let mut words = data.split(' ');
        let spec = words.next()?;
        let columns = columns(spec)?;
        let mut edges = vec![];
        while let Some(gap) = words.next() {
            if !gap
                .strip_prefix('-')
                .unwrap_or(gap)
                .bytes()
                .all(|b| b.is_ascii_digit())
            {
                return None;
            }
            let unit = match words.next()? {
                "0" => 0,
                "1" => 1,
                "2" => 2,
                _ => return None,
            };
            let gap = Gap::checked(gap.parse().ok()?, unit)?;
            if edges.is_empty() && gap.value != 0 {
                return None;
            }
            let rule = match words.next()? {
                "0" => false,
                "1" => true,
                _ => return None,
            };
            edges.push((gap, rule));
        }
        (edges.len() >= 2).then_some(Self {
            spec,
            columns,
            edges,
        })
    }
}
