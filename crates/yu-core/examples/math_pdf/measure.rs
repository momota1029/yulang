use rustybuzz::ttf_parser::Face;
// All inputs fit an i16 coordinate or u16 advance. Round half away from zero.
fn thousandths(units: i32, em: i32) -> i32 {
    (units * 1000 + units.signum() * (em / 2)) / em
}

#[derive(Clone, Copy)]
pub struct Glyph {
    pub symbol: char,
    pub id: u16,
    pub advance: f32,
    dimensions: [i32; 3],
}

pub struct Table {
    constants: [i32; 6],
    pub glyphs: Vec<Glyph>,
}

impl Table {
    pub fn values(&self) -> impl Iterator<Item = i32> + '_ {
        self.constants
            .into_iter()
            .chain(self.glyphs.iter().flat_map(|g| g.dimensions))
    }
}

pub fn measure(data: &[u8], symbols: &str) -> Result<Table, String> {
    let face = Face::parse(data, 0).map_err(|e| e.to_string())?;
    let constants = face
        .tables()
        .math
        .and_then(|math| math.constants)
        .ok_or("missing OpenType MATH constants")?;
    let em = i32::from(face.units_per_em());
    let scale = |units| thousandths(units, em);
    let constants = [
        constants.axis_height(),
        constants.fraction_rule_thickness(),
        constants.fraction_numerator_display_style_shift_up(),
        constants.fraction_denominator_display_style_shift_down(),
        constants.fraction_num_display_style_gap_min(),
        constants.fraction_denom_display_style_gap_min(),
    ]
    .map(|v| scale(i32::from(v.value)));
    let mut glyphs = Vec::new();
    let mut seen = std::collections::HashMap::<char, Glyph>::new();
    for (i, ch) in symbols.char_indices() {
        if let Some(glyph) = seen.get(&ch) {
            glyphs.push(*glyph);
            continue;
        }
        let missing = || format!("no usable glyph for {ch:?} at byte {i}");
        let id = face
            .glyph_index(ch)
            .filter(|id| id.0 != 0)
            .ok_or_else(missing)?;
        let width = face.glyph_hor_advance(id).ok_or_else(missing)?;
        let ink = face.glyph_bounding_box(id).ok_or_else(missing)?;
        let glyph = Glyph {
            symbol: ch,
            id: id.0,
            advance: f32::from(width) / em as f32,
            dimensions: [
                scale(i32::from(width)),
                scale(i32::from(ink.y_max).max(0)),
                scale((-i32::from(ink.y_min)).max(0)),
            ],
        };
        seen.insert(ch, glyph);
        glyphs.push(glyph);
    }
    Ok(Table { constants, glyphs })
}

#[test]
fn normalize_font_units() {
    assert_eq!(thousandths(271, 1000), 271);
    assert_eq!(thousandths(1024, 2048), 500);
    assert_eq!(thousandths(128, 2048), 63);
    assert_eq!(thousandths(-128, 2048), -63);
    assert_eq!(thousandths(0, 2048), 0);
}
