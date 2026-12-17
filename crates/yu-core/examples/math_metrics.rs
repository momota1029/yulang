//! Emit the numeric inputs of notes/verification/yumark-math-box.yu.
//! This probe measures individual unshaped glyphs in face 0 at default settings.
use rustybuzz::ttf_parser::Face;
use std::{env, fs, io};

// All inputs fit an i16 coordinate or u16 advance. Round half away from zero.
fn thousandths(units: i32, em: i32) -> i32 {
    (units * 1000 + units.signum() * (em / 2)) / em
}

fn metrics(data: &[u8], symbols: &str) -> Result<Vec<i32>, String> {
    let face = Face::parse(data, 0).map_err(|e| e.to_string())?;
    let constants = face
        .tables()
        .math
        .and_then(|math| math.constants)
        .ok_or("missing OpenType MATH constants")?;
    let em = i32::from(face.units_per_em());
    let scale = |units| thousandths(units, em);
    let mut result = [
        constants.axis_height(),
        constants.fraction_rule_thickness(),
        constants.fraction_numerator_display_style_shift_up(),
        constants.fraction_denominator_display_style_shift_down(),
        constants.fraction_num_display_style_gap_min(),
        constants.fraction_denom_display_style_gap_min(),
    ]
    .map(|v| scale(i32::from(v.value)))
    .to_vec();
    for (i, ch) in symbols.char_indices() {
        let missing = || format!("no usable glyph for {ch:?} at byte {i}");
        let id = face
            .glyph_index(ch)
            .filter(|id| id.0 != 0)
            .ok_or_else(missing)?;
        let width = face.glyph_hor_advance(id).ok_or_else(missing)?;
        let ink = face.glyph_bounding_box(id).ok_or_else(missing)?;
        result.extend([
            scale(i32::from(width)),
            scale(i32::from(ink.y_max).max(0)),
            scale((-i32::from(ink.y_min)).max(0)),
        ]);
    }
    Ok(result)
}

fn main() -> io::Result<()> {
    let mut args = env::args_os().skip(1);
    let Some(path) = args.next().filter(|_| args.len() == 0) else {
        return Err(io::Error::other("usage: math_metrics FONT"));
    };
    let values = metrics(&fs::read(path)?, "𝑥+12").map_err(io::Error::other)?;
    for value in values {
        println!("{value}");
    }
    Ok(())
}

#[test]
fn normalize_font_units() {
    assert_eq!(thousandths(271, 1000), 271);
    assert_eq!(thousandths(1024, 2048), 500);
    assert_eq!(thousandths(128, 2048), 63);
    assert_eq!(thousandths(-128, 2048), -63);
    assert_eq!(thousandths(0, 2048), 0);
}
