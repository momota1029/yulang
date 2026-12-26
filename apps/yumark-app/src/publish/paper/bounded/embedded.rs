//! Send the most likely first changes before the end of a single HTML response.
//! The renderer has already checked the links and deduplicated each slot. Reuse
//! its decision trees, including when several settings select the same fragment.
use super::{Controls, pack};
use anyhow::{Context, Result, ensure};
use serde::Serialize;
use yu_core::typeset::html::inputs::Choice;

pub(super) struct Embedded {
    pub first: String,
    pub rest: Vec<String>,
    pub prime: bool,
    pub prime_rest: bool,
}

pub(super) fn encode(controls: &Controls) -> Result<Embedded> {
    let whole = || Embedded::new(serde_json::to_vec(&controls.slots)?, vec![]);
    // Avoid an extra gzip member for short papers. Bound the number of tree
    // walks even when a manuscript contains very many links.
    let size = controls
        .slots
        .iter()
        .flat_map(|s| s.variants.iter().flatten())
        .map(String::len)
        .sum::<usize>();
    if size < 128 * 1024 || controls.examples.len() > 64 {
        return whole();
    }
    let order = priorities(controls)?;
    let mut near = 0;
    let mut far = 0;
    for (slot, row) in controls.slots.iter().zip(&order) {
        for (value, priority) in slot.variants.iter().zip(row) {
            if let Some(html) = value {
                match priority {
                    Priority::First => (),
                    Priority::Near => near += html.len(),
                    Priority::Far => far += html.len(),
                }
            }
        }
    }
    if near + far < 64 * 1024 {
        return whole();
    }
    // Repeated arrow keys can use a middle group while the rest is arriving.
    // For small groups the extra gzip header and dictionary reset cost more.
    let split = near >= 16 * 1024 && far >= 64 * 1024;
    let mut rest = vec![Vec::new(); 1 + usize::from(split)];
    let mut first = Vec::with_capacity(controls.slots.len());
    for (slot, row) in controls.slots.iter().zip(order) {
        let variants = slot
            .variants
            .iter()
            .zip(row)
            .map(|(value, priority)| match value.as_deref() {
                Some(html) if priority != Priority::First => {
                    let part = usize::from(split && priority == Priority::Far);
                    rest[part].push(html);
                    Piece::Later(part, rest[part].len() - 1)
                }
                value => Piece::Here(value),
            })
            .collect();
        first.push(First {
            choice: &slot.choice,
            variants,
        });
    }
    Embedded::new(serde_json::to_vec(&first)?, rest)
}

impl Embedded {
    fn new(first: Vec<u8>, rest: Vec<Vec<&str>>) -> Result<Self> {
        // Limit idle work by uncompressed size, including the lookup tables.
        const IDLE: usize = 512 * 1024;
        let mut size = first.len();
        let mut data = Self {
            first: pack(&first)?,
            rest: Vec::new(),
            prime: size <= IDLE,
            prime_rest: false,
        };
        for part in rest {
            let raw = serde_json::to_vec(&part)?;
            size += raw.len();
            data.rest.push(pack(&raw)?);
        }
        data.prime_rest = !data.rest.is_empty() && size <= IDLE;
        Ok(data)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Priority {
    First,
    Near,
    Far,
}

fn priorities(controls: &Controls) -> Result<Vec<Vec<Priority>>> {
    let mut mask: Vec<_> = controls
        .slots
        .iter()
        .map(|s| vec![Priority::Far; s.variants.len()])
        .collect();
    let mut mark = |values: &[i32], priority| -> Result<()> {
        ensure!(
            values.len() == controls.axes.len(),
            "Incomplete paper setting."
        );
        for (slot, row) in controls.slots.iter().zip(&mut mask) {
            let index = slot
                .choice
                .select(|i| values[i])
                .context("Missing paper choice.")?;
            let entry = row.get_mut(index).context("Missing paper variant.")?;
            *entry = (*entry).min(priority);
        }
        Ok(())
    };
    let mut next = Vec::with_capacity(controls.axes.len());
    for (i, axis) in controls.axes.iter().enumerate() {
        // Arrow keys and Home/End, including the initial limit of a child.
        let high = axis.parent.map_or(axis.high, |p| controls.axes[p].initial);
        let steps = [axis.low, high].into_iter().chain(
            (-4..=4)
                .filter_map(|delta| axis.initial.checked_add(delta))
                .filter(|&n| n > axis.low && n < high),
        );
        for n in steps {
            if n == axis.initial {
                continue;
            }
            // Match clamp() in the reader. A decrease can constrain children
            // and grandchildren in the same change, in declaration order.
            next.clear();
            for (j, a) in controls.axes.iter().enumerate() {
                let high = a.parent.map_or(a.high, |k| next[k]);
                next.push(if j == i { n } else { a.initial }.min(high));
            }
            let first = n == axis.low || n == high || n.abs_diff(axis.initial) == 1;
            mark(
                &next,
                if first {
                    Priority::First
                } else {
                    Priority::Near
                },
            )?;
        }
    }
    for example in &controls.examples {
        mark(example, Priority::First)?;
    }
    Ok(mask)
}

#[derive(Serialize)]
struct First<'a> {
    choice: &'a Choice,
    variants: Vec<Piece<'a>>,
}

// null reuses the initial node. [part, index] addresses a trailing string.
#[derive(Serialize)]
#[serde(untagged)]
enum Piece<'a> {
    Here(Option<&'a str>),
    Later(usize, usize),
}
