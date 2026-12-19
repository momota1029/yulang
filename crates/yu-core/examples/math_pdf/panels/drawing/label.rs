use super::{Align, Ink, Label};
use yu_core::typeset::pdf::FormulaText;

pub struct PlacedLabel {
    pub face: usize,
    pub size: i32,
    pub baseline: [i64; 2],
    pub color: Ink,
    pub text: String,
    pub run: FormulaText,
}

impl Label<'_> {
    // A label may be computed dynamically. Shape the actual value once
    // with the body face selected at this drawing, before line layout.
    pub fn shape(
        self,
        size: [i32; 2],
        face: usize,
        fonts: &[impl AsRef<[u8]>],
    ) -> Result<(PlacedLabel, usize), String> {
        let bytes = fonts.get(face).ok_or("unknown drawing label font")?;
        let run = FormulaText::measure(bytes.as_ref(), self.text)
            .map_err(|error| format!("cannot shape drawing label: {error:?}"))?;
        let baseline = self.place(size, &run)?;
        let cost = run.glyphs.len();
        Ok((
            PlacedLabel {
                face,
                size: self.size,
                baseline,
                color: self.color,
                text: self.text.to_owned(),
                run,
            },
            cost,
        ))
    }

    fn place(&self, [w, h]: [i32; 2], run: &FormulaText) -> Result<[i64; 2], &'static str> {
        let scaled = |n: u64| (i128::from(n) * i128::from(self.size) + 500) / 1000;
        let width = scaled(run.width);
        let up = scaled(run.up);
        let down = scaled(run.down);
        let [x, y] = self.at.map(i128::from);
        let left = x - match self.align {
            Align::Start => 0,
            Align::Center => width / 2,
            Align::End => width,
        };
        let top = y - (up + down) / 2;
        if left < 0 || left + width > i128::from(w) || top < 0 || top + up + down > i128::from(h) {
            return Err("label outside drawing");
        }
        Ok([left as i64, (top + up) as i64])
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
        at: [5000, 3000],
        size: 1500,
        color: [0; 3],
        align: Align::Center,
        text: "図形",
    };
    let area = [8000, 4000];
    assert_eq!(label.place(area, &run).unwrap(), [3500, 3450]);
    label.align = Align::Start;
    assert_eq!(label.place(area, &run).unwrap(), [5000, 3450]);
    assert!(label.place([7999, 4000], &run).is_err());
    label.align = Align::End;
    assert_eq!(label.place(area, &run).unwrap(), [2000, 3450]);
    assert!(label.place([8000, 3749], &run).is_err());
}
