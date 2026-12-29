use super::{Align, Ink, Label};
use std::collections::{BTreeMap, btree_map::Entry};
use yu_core::typeset::pdf::{FormulaShaper, FormulaText};

pub struct PlacedLabel {
    pub face: usize,
    pub size: f64,
    pub baseline: [f64; 2],
    pub turn: f64,
    pub color: Ink,
    pub text: String,
    pub run: FormulaText,
}

impl Label<'_> {
    // A label may be computed dynamically. Shape the actual value once
    // with the body face selected at this drawing, before line layout.
    pub fn shape<'font>(
        &self,
        size: [f64; 2],
        face: usize,
        fonts: &'font [impl AsRef<[u8]>],
        shapers: &mut BTreeMap<usize, FormulaShaper<'font>>,
    ) -> Result<(PlacedLabel, usize), String> {
        let fail = |error| format!("cannot shape drawing label: {error:?}");
        let shaper = match shapers.entry(face) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                let bytes = fonts.get(face).ok_or("unknown drawing label font")?;
                entry.insert(FormulaShaper::new(bytes.as_ref()).map_err(fail)?)
            }
        };
        let run = shaper.measure(self.text).map_err(fail)?;
        let baseline = self.place(size, &run)?;
        let cost = run.glyphs.len();
        Ok((
            PlacedLabel {
                face,
                size: self.size,
                baseline,
                turn: self.turn,
                color: self.color,
                text: self.text.to_owned(),
                run,
            },
            cost,
        ))
    }

    fn place(&self, [w, h]: [f64; 2], run: &FormulaText) -> Result<[f64; 2], &'static str> {
        let scaled = |n: u64| n as f64 * self.size / 1000.;
        let width = scaled(run.width);
        let up = scaled(run.up);
        let down = scaled(run.down);
        let [x, y] = self.at;
        let left = x - match self.align {
            Align::Start => 0.,
            Align::Center => width / 2.,
            Align::End => width,
        };
        let top = y - (up + down) / 2.;
        if self.turn != 0. {
            let (s, c) = self.turn.to_radians().sin_cos();
            let rotate =
                |a: f64, b: f64| [x + (a - x) * c - (b - y) * s, y + (a - x) * s + (b - y) * c];
            for a in [left, left + width] {
                for b in [top, top + up + down] {
                    let [u, v] = rotate(a, b);
                    if u < -1e-7 || u > w + 1e-7 || v < -1e-7 || v > h + 1e-7 {
                        return Err("label outside drawing");
                    }
                }
            }
            return Ok(rotate(left, top + up));
        }
        if left < 0. || left + width > w || top < 0. || top + up + down > h {
            return Err("label outside drawing");
        }
        Ok([left, top + up])
    }
}

#[test]
fn drawing_label_aligns_on_ink_height_and_advance_at_the_requested_size() {
    let run = FormulaText {
        glyphs: vec![],
        width: 2000,
        up: 800,
        down: 200,
    };
    let mut label = Label {
        at: [5000.25, 3000.125],
        turn: 0.,
        size: 1500.25,
        color: [0; 3],
        align: Align::Center,
        text: "図形",
    };
    let area = [8000.75, 4000.];
    assert_eq!(label.place(area, &run).unwrap(), [3500., 3450.2]);
    label.align = Align::Start;
    assert_eq!(label.place(area, &run).unwrap(), [5000.25, 3450.2]);
    assert!(label.place([8000.74, 4000.], &run).is_err());
    label.align = Align::End;
    assert_eq!(label.place(area, &run).unwrap(), [1999.75, 3450.2]);
    assert!(label.place([8000.75, 3750.24], &run).is_err());
}

#[test]
fn turn_about_the_anchor_before_checking_the_canvas() {
    let run = FormulaText {
        glyphs: vec![],
        width: 2000,
        up: 800,
        down: 200,
    };
    let mut label = Label {
        at: [500., 1000.],
        turn: -90.,
        size: 1000.,
        color: [0; 3],
        align: Align::Center,
        text: "axis",
    };
    let [x, y] = label.place([1000., 2000.], &run).unwrap();
    assert!((x - 800.).abs() < 1e-6 && (y - 2000.).abs() < 1e-6);
    assert!(label.place([999., 2000.], &run).is_err());
    label.turn = 45.;
    assert!(label.place([1000., 2000.], &run).is_err());
    label.at = [1500., 1500.];
    assert!(label.place([3000., 3000.], &run).is_ok());
}
