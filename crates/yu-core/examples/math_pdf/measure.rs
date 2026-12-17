use rustybuzz::ttf_parser::{Face, GlyphId};

// All inputs fit an i16 coordinate or u16 advance. Round half away from zero.
fn thousandths(units: i32, em: i32) -> i32 {
    (units * 1000 + units.signum() * (em / 2)) / em
}

#[derive(Clone, Copy)]
pub struct Glyph {
    pub symbol: char,
    pub id: u16,
    pub advance: f32,
    dimensions: [i32; 4],
}

pub struct Table {
    constants: [i32; 6],
    extra: Vec<i32>,
    pub glyphs: Vec<Glyph>,
}

impl Table {
    pub fn values(&self) -> impl Iterator<Item = i32> + '_ {
        let fields = if self.extra.is_empty() { 3 } else { 4 };
        self.constants
            .into_iter()
            .chain(self.extra.iter().copied())
            .chain(
                self.glyphs
                    .iter()
                    .flat_map(move |g| g.dimensions.into_iter().take(fields)),
            )
    }
}

pub fn table(data: &[u8], symbols: &str, layout: bool) -> Result<Table, String> {
    let face = Face::parse(data, 0).map_err(|e| e.to_string())?;
    let constants = face
        .tables()
        .math
        .and_then(|math| math.constants)
        .ok_or("missing OpenType MATH constants")?;
    let em = i32::from(face.units_per_em());
    let scale = |units| thousandths(units, em);
    let fraction = [
        constants.axis_height(),
        constants.fraction_rule_thickness(),
        constants.fraction_numerator_display_style_shift_up(),
        constants.fraction_denominator_display_style_shift_down(),
        constants.fraction_num_display_style_gap_min(),
        constants.fraction_denom_display_style_gap_min(),
    ]
    .map(|v| scale(i32::from(v.value)));
    let corrections = face
        .tables()
        .math
        .and_then(|m| m.glyph_info)
        .and_then(|info| info.italic_corrections);
    let read = |id: GlyphId, ch| -> Option<Glyph> {
        let width = face.glyph_hor_advance(id)?;
        let ink = face.glyph_bounding_box(id)?;
        Some(Glyph {
            symbol: ch,
            id: id.0,
            advance: f32::from(width) / em as f32,
            dimensions: [
                scale(i32::from(width)),
                scale(i32::from(ink.y_max).max(0)),
                scale((-i32::from(ink.y_min)).max(0)),
                corrections
                    .and_then(|values| values.get(id))
                    .map_or(0, |v| scale(i32::from(v.value))),
            ],
        })
    };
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
        let glyph = read(id, ch).ok_or_else(missing)?;
        seen.insert(ch, glyph);
        glyphs.push(glyph);
    }
    let mut extra = Vec::new();
    if layout {
        // The library chooses the script size and vertical variant. All
        // distances and both scale factors use 1000 as the unit.
        extra.extend([
            i32::from(constants.script_percent_scale_down()) * 10,
            i32::from(constants.script_script_percent_scale_down()) * 10,
        ]);
        extra.extend(
            [
                constants.superscript_shift_up(),
                constants.superscript_bottom_min(),
                constants.superscript_baseline_drop_max(),
                constants.space_after_script(),
                constants.radical_display_style_vertical_gap(),
                constants.radical_rule_thickness(),
                constants.radical_extra_ascender(),
                constants.subscript_shift_down(),
                constants.subscript_top_max(),
                constants.subscript_baseline_drop_min(),
            ]
            .map(|m| scale(i32::from(m.value))),
        );
        // The ordinary symbol slots stay stable. Append the radical and
        // its prepared sizes as a contiguous range for size selection.
        let start = glyphs.len();
        if let Some(&root) = seen.get(&'√') {
            glyphs.push(root);
            let id = GlyphId(root.id);
            if let Some(construction) = face
                .tables()
                .math
                .and_then(|m| m.variants)
                .and_then(|v| v.vertical_constructions.get(id))
            {
                for v in construction.variants {
                    if v.variant_glyph != id {
                        glyphs.push(read(v.variant_glyph, '√').ok_or("invalid radical variant")?);
                    }
                }
            }
        }
        extra.extend([start as i32, glyphs.len() as i32]);
        // The layout program selects the style at each math node.
        extra.extend(
            [
                constants.fraction_numerator_shift_up(),
                constants.fraction_denominator_shift_down(),
                constants.fraction_numerator_gap_min(),
                constants.fraction_denominator_gap_min(),
                constants.radical_vertical_gap(),
                constants.superscript_shift_up_cramped(),
                constants.sub_superscript_gap_min(),
                constants.superscript_bottom_max_with_subscript(),
            ]
            .map(|m| scale(i32::from(m.value))),
        );
    }
    Ok(Table {
        constants: fraction,
        extra,
        glyphs,
    })
}

#[test]
fn normalize_font_units() {
    assert_eq!(thousandths(271, 1000), 271);
    assert_eq!(thousandths(1024, 2048), 500);
    assert_eq!(thousandths(128, 2048), 63);
    assert_eq!(thousandths(-128, 2048), -63);
    assert_eq!(thousandths(0, 2048), 0);
}
