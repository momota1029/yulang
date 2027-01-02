use rustybuzz::ttf_parser::{Face, GlyphId, name_id};

// A formula may also need glyphs absent from its spelling (italic
// identifiers, fences, the radical, and the base characters of accents).
pub const SYMBOLS: &str = concat!(
    "𝑎𝑏𝑐𝑑𝑒𝑓𝑔ℎ𝑖𝑗𝑘𝑙𝑚𝑛𝑜𝑝𝑞𝑟𝑠𝑡𝑢𝑣𝑤𝑥𝑦𝑧",
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789",
    "+−=√()[]{}|‖.,;:!?/×÷⋅±∓∗∘≤≥<>≠≈∼≡∈∉⊂⊃⊆⊇∩∪∅∀∃∧∨¬",
    "→←↔⇒⇐⇔∑∫∏∞∂∇⋯…⋮⋱⏞⏟ℕℤℚℝℂ",
    "αβγδεζηθικλμνξοπρστυφχψωΓΔΘΛΞΠΣΥΦΨΩ",
    "ϵϑϕϖϱςℓ≔≕⟨⟩⟶⟵⟺≺≻⪯⪰≼≽∣∥∬⋃⋂□⌊⌋⌈⌉′″∝≃≅⊥⊕⊗⊤∖°†‡",
    "𝒜ℬ𝒞𝒟ℰℱ𝒢ℋℐ𝒥𝒦ℒℳ𝒩𝒪𝒫𝒬ℛ𝒮𝒯𝒰𝒱𝒲𝒳𝒴𝒵",
    "𝔸𝔹𝔻𝔼𝔽𝔾ℍ𝕀𝕁𝕂𝕃𝕄𝕆ℙ𝕊𝕋𝕌𝕍𝕎𝕏𝕐",
    "𝖠𝖡𝖢𝖣𝖤𝖥𝖦𝖧𝖨𝖩𝖪𝖫𝖬𝖭𝖮𝖯𝖰𝖱𝖲𝖳𝖴𝖵𝖶𝖷𝖸𝖹",
    "–—↦≶≷",
    "♯♭♮⊠⊞⊟⊡≢",
    "𝙰𝙱𝙲𝙳𝙴𝙵𝙶𝙷𝙸𝙹𝙺𝙻𝙼𝙽𝙾𝙿𝚀𝚁𝚂𝚃𝚄𝚅𝚆𝚇𝚈𝚉",
    "𝚊𝚋𝚌𝚍𝚎𝚏𝚐𝚑𝚒𝚓𝚔𝚕𝚖𝚗𝚘𝚙𝚚𝚛𝚜𝚝𝚞𝚟𝚠𝚡𝚢𝚣",
    "𝟶𝟷𝟸𝟹𝟺𝟻𝟼𝟽𝟾𝟿",
    "𝕒𝕓𝕔𝕕𝕖𝕗𝕘𝕙𝕚𝕛𝕜𝕝𝕞𝕟𝕠𝕡𝕢𝕣𝕤𝕥𝕦𝕧𝕨𝕩𝕪𝕫",
    "𝟘𝟙𝟚𝟛𝟜𝟝𝟞𝟟𝟠𝟡",
    // Also needed inside macros: those glyphs never occur literally
    // in the unexpanded markup used to build the PDF font tables.
    "§ıȷΑϰ•ℏ℘ℵ↖↗↘↙↛↞↠↩↪↼↽⇀⇁⇄⇆⇌⇜∄∋∐∠∡∤∦∭∮∴∵≀≍≒≪≫≰≱≲≳",
    "≇≁≄≉≮≯⋠⋡⊀⊁⊈⊉⊊⊋⊎⊑⊒⊓⊔⊖⊘⊢⊨⊩⊬⊲⊳⊴⊵⋀⋁⋆⋉⋐⋑▪▷◁◊✓⟷⨀⨁⨂⨄⨌⩽⩾𝜜\\",
    "⨆⇝⇓⇑⇕↕▲▼◀▶⊄⊅↓△↑⟼⟹⟸⋊⊙⋄⊣&⌞⌟⌜⌝≍ℶℷℸ↾↿⇂⇃⊛⨿≐∁",
    "𝔄𝔅ℭ𝔇𝔈𝔉𝔊ℌℑ𝔍𝔎𝔏𝔐𝔑𝔒𝔓𝔔ℜ𝔖𝔗𝔘𝔙𝔚𝔛𝔜ℨ",
    "𝔞𝔟𝔠𝔡𝔢𝔣𝔤𝔥𝔦𝔧𝔨𝔩𝔪𝔫𝔬𝔭𝔮𝔯𝔰𝔱𝔲𝔳𝔴𝔵𝔶𝔷",
    "𝐀𝐁𝐂𝐃𝐄𝐅𝐆𝐇𝐈𝐉𝐊𝐋𝐌𝐍𝐎𝐏𝐐𝐑𝐒𝐓𝐔𝐕𝐖𝐗𝐘𝐙𝐚𝐛𝐜𝐝𝐞𝐟𝐠𝐡𝐢𝐣𝐤𝐥𝐦𝐧𝐨𝐩𝐪𝐫𝐬𝐭𝐮𝐯𝐰𝐱𝐲𝐳",
    "𝟎𝟏𝟐𝟑𝟒𝟓𝟔𝟕𝟖𝟗",
    "𝖺𝖻𝖼𝖽𝖾𝖿𝗀𝗁𝗂𝗃𝗄𝗅𝗆𝗇𝗈𝗉𝗊𝗋𝗌𝗍𝗎𝗏𝗐𝗑𝗒𝗓",
    "𝟢𝟣𝟤𝟥𝟦𝟧𝟨𝟩𝟪𝟫",
    "𝑨𝑩𝑪𝑫𝑬𝑭𝑮𝑯𝑰𝑱𝑲𝑳𝑴𝑵𝑶𝑷𝑸𝑹𝑺𝑻𝑼𝑽𝑾𝑿𝒀𝒁𝒂𝒃𝒄𝒅𝒆𝒇𝒈𝒉𝒊𝒋𝒌𝒍𝒎𝒏𝒐𝒑𝒒𝒓𝒔𝒕𝒖𝒗𝒘𝒙𝒚𝒛",
    "𝜞𝜟𝜣𝜦𝜩𝜫𝜮𝜰𝜱𝜳𝜴𝜶𝜷𝜸𝜹𝜺𝜻𝜼𝜽𝜾𝜿𝝀𝝁𝝂𝝃𝝄𝝅𝝆𝝇𝝈𝝉𝝊𝝋𝝌𝝍𝝎𝝐𝝑𝝒𝝓𝝔𝝕",
    "𝐴𝐵𝐶𝐷𝐸𝐹𝐺𝐻𝐼𝐽𝐾𝐿𝑀𝑁𝑂𝑃𝑄𝑅𝑆𝑇𝑈𝑉𝑊𝑋𝑌𝑍",
    "𝛼𝛽𝛾𝛿𝜀𝜁𝜂𝜃𝜄𝜅𝜆𝜇𝜈𝜉𝜊𝜋𝜌𝜍𝜎𝜏𝜐𝜑𝜒𝜓𝜔𝜕𝜖𝜗𝜙𝜚𝜛",
    "⇇⇉⇍⇏⇎ΒΕΖΗΙΚΜΝΟΡΤΧ#",
);

// All inputs fit an i16 coordinate or u16 advance. Round half away from zero.
fn thousandths(units: i32, em: i32) -> i32 {
    (units * 1000 + units.signum() * (em / 2)) / em
}

#[derive(Clone, Copy)]
pub struct Glyph {
    pub symbol: char,
    pub id: u16,
    pub advance: f32,
    pub outline: bool,
    dimensions: [i32; 4],
    ink: [i32; 2],
}

impl Glyph {
    pub(super) fn ink_center(self) -> f32 {
        (self.ink[0] + self.ink[1]) as f32 / 2000.
    }
}

#[path = "measure/newtx.rs"]
mod newtx;
#[path = "measure/optical.rs"]
pub(super) mod optical;
#[path = "measure/script.rs"]
mod script;
#[path = "measure/tex_metrics.rs"]
mod tex_metrics;

pub(super) fn bullet_advances() -> [f32; 7] {
    tex_metrics::advances('•')
        .expect("CMSY bullet metrics")
        .map(|fix| fix as f32 / 1_048_576.)
}

pub(super) fn matches_name(face: &Face<'_>, expected: &str) -> bool {
    face.names().into_iter().any(|name| {
        name.name_id == name_id::POST_SCRIPT_NAME
            && if name.is_unicode() {
                name.name
                    .iter()
                    .copied()
                    .eq(expected.bytes().flat_map(|b| [0, b]))
            } else {
                name.name == expected.as_bytes()
            }
    })
}

pub struct Table {
    /// Start of the TeX slot directory in extra, for the standard math face.
    optical_directory: Option<usize>,
    pub script: Option<script::ScriptFace>,
    /// The ink of the text-size vertical bar, in em units. Its outline
    /// also supplies a selectable stem for CMEX extensible delimiters.
    pub bar_bounds: Option<[f32; 4]>,
    constants: [i32; 6],
    extra: Vec<i32>,
    pub glyphs: Vec<Glyph>,
}

impl Table {
    pub(super) fn inline_advance(&self, slot: usize, design: usize) -> Option<f64> {
        let c = self.glyphs.get(slot)?.symbol;
        let fix = tex_metrics::advances(c)?[design];
        Some(f64::from(fix) * 1000. / 1_048_576.)
    }

    pub(super) fn inline_italic(&self, slot: usize, design: usize) -> Option<f64> {
        let c = self.glyphs.get(slot)?.symbol;
        let fix = tex_metrics::italic(c)[design];
        Some(f64::from(fix) * 1000. / 1_048_576.)
    }

    /// OT1 operators use the roman text font. Variables, symbols and
    /// extensible delimiters do not participate in pdfTeX font expansion.
    pub(super) fn roman_advance(&self, slot: usize, bp: f32, modern: bool) -> Option<(char, u32)> {
        let c = self.glyphs.get(slot)?.symbol;
        if !tex_metrics::ROMAN.contains(c) {
            return None;
        }
        let pt = bp * (72.27 / 72.);
        let design = [5.5, 6.5, 7.5, 8.5, 9.5, 11.5].partition_point(|&limit| pt >= limit);
        let face = if modern {
            tex_metrics::lmodern(c)
        } else {
            None
        };
        let width = face.or_else(|| tex_metrics::dimensions(c))?[design][0];
        Some((c, u32::try_from(width).ok()?))
    }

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

// Preserve the four-word metric records and the vertical directory.
// A final relative offset before the metrics locates a sparse entry per
// actual glyph, including the chosen display variants of large operators.
fn append_corners(
    glyphs: &[Glyph],
    info: Option<rustybuzz::ttf_parser::math::KernInfos<'_>>,
    extra: &mut Vec<i32>,
    em: i32,
    header: usize,
) -> Result<i32, String> {
    let offset = |n: usize| i32::try_from(header + n).map_err(|_| "large MATH table");
    let directory = extra.len();
    extra.resize(directory + glyphs.len(), 0);
    let mut seen = std::collections::HashMap::new();
    for (slot, g) in glyphs.iter().enumerate() {
        if let Some(&at) = seen.get(&g.id) {
            extra[directory + slot] = at;
            continue;
        }
        let corners = match info.and_then(|table| table.get(GlyphId(g.id))) {
            Some(k) => [k.top_right, k.top_left, k.bottom_right, k.bottom_left],
            None => [None, None, None, None],
        };
        // Normal box extents are clamped to the baseline. Retain signed
        // ink edges when the entire glyph lies above or below that line.
        if corners.iter().all(Option::is_none) && g.ink[0] >= 0 && g.ink[1] <= 0 {
            continue;
        }
        let at = extra.len();
        let record = offset(at)?;
        extra[directory + slot] = record;
        seen.insert(g.id, record);
        extra.extend(g.ink);
        extra.extend([0; 4]);
        for (side, corner) in corners.into_iter().enumerate() {
            let Some(table) = corner else { continue };
            extra[at + 2 + side] = offset(extra.len())?;
            extra.push(table.count().into());
            for i in 0..table.count() {
                let h = table.height(i).ok_or("invalid MATH kern height")?;
                extra.push(thousandths(h.value.into(), em));
            }
            for i in 0..=table.count() {
                let v = table.kern(i).ok_or("invalid MATH kern value")?;
                extra.push(thousandths(v.value.into(), em));
            }
        }
    }
    Ok(offset(directory)?)
}

// OpenType math fonts can provide distinct optical sizes for script
// and scriptscript. Keep the original slot when the font has no alternate.
fn script_glyph(face: &Face<'_>, id: GlyphId, level: u16) -> Option<GlyphId> {
    use rustybuzz::ttf_parser::{
        Tag,
        gsub::{SingleSubstitution, SubstitutionSubtable},
    };
    let gsub = face.tables().gsub?;
    let feature = gsub.features.find(Tag::from_bytes(b"ssty"))?;
    for index in feature.lookup_indices {
        let lookup = gsub.lookups.get(index)?;
        for sub in lookup.subtables.into_iter::<SubstitutionSubtable>() {
            match sub {
                SubstitutionSubtable::Alternate(a) => {
                    if let Some(i) = a.coverage.get(id) {
                        let choices = a.alternate_sets.get(i)?.alternates;
                        return choices.get(level).or_else(|| choices.get(0));
                    }
                }
                SubstitutionSubtable::Single(SingleSubstitution::Format1 { coverage, delta })
                    if coverage.get(id).is_some() =>
                {
                    return Some(GlyphId(id.0.wrapping_add_signed(delta)));
                }
                SubstitutionSubtable::Single(SingleSubstitution::Format2 {
                    coverage,
                    substitutes,
                }) => {
                    if let Some(i) = coverage.get(id) {
                        return substitutes.get(i);
                    }
                }
                _ => {}
            }
        }
    }
    None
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
            outline: false,
            ink: [scale(ink.y_max.into()), scale(ink.y_min.into())],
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
    let mut optical_directory = None;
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
        // Offsets 18 and 19 are relative to the start of this face.
        extra.extend([0, 0]);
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
        extra.push(scale(i32::from(constants.display_operator_min_height())));
        extra.extend(
            [
                constants.upper_limit_gap_min(),
                constants.upper_limit_baseline_rise_min(),
                constants.lower_limit_gap_min(),
                constants.lower_limit_baseline_drop_min(),
            ]
            .map(|m| scale(i32::from(m.value))),
        );
        let variants = face.tables().math.and_then(|m| m.variants);
        extra.push(variants.map_or(0, |v| scale(v.min_connector_overlap.into())));

        // Slot order is part of the drawing protocol. Leave the input prefix
        // intact and point into a sparse catalogue of vertical constructions.
        let directory = extra.len();
        let count = glyphs.len();
        extra.resize(directory + count, 0);
        let mut offsets = std::collections::HashMap::new();
        for i in 0..count {
            let g = glyphs[i];
            let id = GlyphId(g.id);
            if let Some(&offset) = offsets.get(&g.symbol) {
                extra[directory + i] = offset;
                continue;
            }
            let Some(recipe) = variants.and_then(|v| v.vertical_constructions.get(id)) else {
                continue;
            };
            let offset =
                i32::try_from(fraction.len() + extra.len()).map_err(|_| "large MATH table")?;
            extra[directory + i] = offset;
            offsets.insert(g.symbol, offset);
            // Two half-open ranges sharing an endpoint: prepared sizes,
            // then parts in bottom-to-top order. The base is already at i.
            extra.push(glyphs.len() as i32);
            for v in recipe.variants {
                if v.variant_glyph != id {
                    glyphs.push(read(v.variant_glyph, g.symbol).ok_or("invalid vertical variant")?);
                }
            }
            extra.push(glyphs.len() as i32);
            let end = extra.len();
            extra.push(0);
            if let Some(assembly) = recipe.assembly {
                // Only one non-repeating part contributes text to the PDF.
                // Extenders and other parts are drawn as outlines.
                let mut mapped = false;
                for part in assembly.parts {
                    let mut piece =
                        read(part.glyph_id, g.symbol).ok_or("invalid vertical assembly")?;
                    piece.outline = mapped || part.part_flags.extender();
                    mapped |= !piece.outline;
                    glyphs.push(piece);
                    extra.extend([
                        scale(part.start_connector_length.into()),
                        scale(part.end_connector_length.into()),
                        scale(part.full_advance.into()),
                        i32::from(part.part_flags.extender()),
                    ]);
                }
            }
            extra[end] = glyphs.len() as i32;
        }
        // Horizontal constructions have fixed directory slots. In particular,
        // the arrow in a relation and the arrow carrying a note can coexist.
        let horizontal =
            i32::try_from(fraction.len() + extra.len()).map_err(|_| "large MATH table")?;
        let base = extra.len();
        extra.resize(base + 7, 0);
        for (k, ch) in ['⏞', '⏟', '→', '←', '\u{302}', '\u{303}', '↦']
            .into_iter()
            .enumerate()
        {
            let Some(id) = face.glyph_index(ch) else {
                continue;
            };
            let Some(recipe) = variants.and_then(|v| v.horizontal_constructions.get(id)) else {
                continue;
            };
            extra[base + k] =
                i32::try_from(fraction.len() + extra.len()).map_err(|_| "large MATH table")?;
            let piece = |id| -> Result<Glyph, String> {
                let mut g = read(id, ch).ok_or("invalid horizontal piece")?;
                // Keep both signed edges. Braces and arrows can sit entirely
                // above the baseline, which the spacing must not count twice.
                g.dimensions[1] = g.ink[0];
                g.dimensions[2] = -g.ink[1];
                Ok(g)
            };
            extra.push(glyphs.len() as i32);
            for v in recipe.variants {
                let mut g = piece(v.variant_glyph)?;
                g.dimensions[0] = scale(v.advance_measurement.into());
                glyphs.push(g);
            }
            extra.push(glyphs.len() as i32);
            let end = extra.len();
            extra.push(0);
            if let Some(assembly) = recipe.assembly {
                let mut mapped = false;
                for part in assembly.parts {
                    let mut g = piece(part.glyph_id)?;
                    g.outline = mapped || part.part_flags.extender();
                    mapped |= !g.outline;
                    glyphs.push(g);
                    extra.extend([
                        scale(part.start_connector_length.into()),
                        scale(part.end_connector_length.into()),
                        scale(part.full_advance.into()),
                        i32::from(part.part_flags.extender()),
                    ]);
                }
            }
            extra[end] = glyphs.len() as i32;
        }
        // Combining marks are not standalone grapheme clusters in the
        // caller's symbol string. Give them stable slots of their own.
        let info = face.tables().math.and_then(|m| m.glyph_info);
        let mut accent_slot = |ch| {
            let mark = face
                .glyph_index(ch)
                .filter(|id| id.0 != 0)
                .and_then(|id| read(id, ch));
            if let Some(g) = mark {
                let slot = glyphs.len() as i32;
                glyphs.push(g);
                slot
            } else {
                -1
            }
        };
        // Keep the original decoration header, anchors and horizontal
        // directory offsets intact. The relation overlay is at -10 and
        // the accents at -9..-1 relative to the header.
        let overlay = accent_slot('\u{338}');
        extra.push(overlay);
        extra.extend(
            [
                '\u{30c}', '\u{301}', '\u{300}', '\u{307}', '\u{308}', '\u{20db}', '\u{20dc}',
                '\u{306}', '\u{30a}',
            ]
            .map(&mut accent_slot),
        );
        let decoration =
            i32::try_from(fraction.len() + extra.len()).map_err(|_| "large MATH table")?;
        extra.extend(
            [
                constants.accent_base_height(),
                constants.overbar_vertical_gap(),
                constants.overbar_rule_thickness(),
                constants.overbar_extra_ascender(),
                constants.underbar_vertical_gap(),
                constants.underbar_rule_thickness(),
                constants.underbar_extra_descender(),
            ]
            .map(|m| scale(m.value.into())),
        );
        extra.extend(['\u{0302}', '\u{0303}', '\u{20d7}', '\u{0304}'].map(accent_slot));
        // A separate directory keeps the vertical construction indices
        // stable. Append alternate glyphs before computing their anchors.
        let mut stack_data = Vec::with_capacity(6 + count * 2);
        stack_data.extend(
            [
                constants.stack_top_display_style_shift_up(),
                constants.stack_bottom_display_style_shift_down(),
                constants.stack_display_style_gap_min(),
                constants.stack_top_shift_up(),
                constants.stack_bottom_shift_down(),
                constants.stack_gap_min(),
            ]
            .map(|m| scale(m.value.into())),
        );
        for i in 0..count {
            let g = glyphs[i];
            let mut prev = None;
            for level in 0..2 {
                let alt = script_glyph(&face, GlyphId(g.id), level)
                    .filter(|id| id.0 != 0 && id.0 != g.id)
                    .and_then(|id| read(id, g.symbol));
                let slot = match alt {
                    Some(alt)
                        if prev == Some(alt.id) && tex_metrics::dimensions(g.symbol).is_none() =>
                    {
                        glyphs.len() - 1
                    }
                    Some(alt) => {
                        prev = Some(alt.id);
                        glyphs.push(alt);
                        glyphs.len() - 1
                    }
                    // Even a shared outline can have a different TeX
                    // advance at 7pt and 5pt (operators and parentheses).
                    None if tex_metrics::dimensions(g.symbol).is_some() => {
                        glyphs.push(g);
                        glyphs.len() - 1
                    }
                    None => i,
                };
                stack_data.push(i32::try_from(slot).map_err(|_| "large MATH table")?);
            }
        }
        // Latin Modern puts the round AMS outline at U+2300. STIX
        // already has the round form at U+2205. Select the wider
        // outline but retain U+2205 for PDF search and accessibility.
        let alternate = seen.get(&'∅').map(|plain| {
            let glyph = face
                .glyph_index('⌀')
                .and_then(|id| read(id, '∅'))
                .filter(|g| g.advance > plain.advance)
                .unwrap_or(*plain);
            glyphs.push(glyph);
            glyphs.len() - 1
        });
        // A private slot after the ssty directory lets both spellings
        // share one Unicode scalar without changing the input alphabet.
        stack_data.push(alternate.map_or(-1, |i| i as i32));
        stack_data.extend(tex_metrics::VARNOTHING.into_iter().flatten());
        let anchors = info.and_then(|i| i.top_accent_attachments);
        let extended = info.and_then(|i| i.extended_shapes);
        for g in &glyphs {
            let id = GlyphId(g.id);
            // A solidus overlays a relation at the middle of its ink.
            // Unlike top accents its anchor is not supplied by MATH.
            let anchor = if g.symbol == '\u{338}' {
                face.glyph_bounding_box(id)
                    .map(|b| thousandths(i32::from(b.x_min) + i32::from(b.x_max), 2 * em))
            } else {
                anchors
                    .and_then(|a| a.get(id))
                    .map(|a| scale(a.value.into()))
            };
            extra.push(anchor.unwrap_or(i32::MIN));
            extra.push(i32::from(
                extended.is_some_and(|coverage| coverage.contains(id)),
            ));
        }
        // Each glyph's attachment and extended-shape flag must immediately
        // follow the eleven decoration entries, including in older manuscripts.
        // Optional companion script face starts one word before the stack directory.
        extra.push(-1);
        let stacks = i32::try_from(fraction.len() + extra.len()).map_err(|_| "large MATH table")?;
        // Relative directory, indexed by the actual base or ssty slot.
        // Imported TeX can request TFM advances without changing the
        // OpenType metrics or the actual outline used for rendering.
        let tex = i32::try_from(fraction.len() + extra.len() + stack_data.len())
            .map_err(|_| "large MATH table")?;
        let mut directory = vec![0; 1 + glyphs.len()];
        directory[0] = glyphs.len() as i32;
        // The zero-advance CMSY slash is a combining mark in Unicode.
        // Give its private slot a TFM bank and the optical companion
        // outline just like a base glyph, without adding it to SYMBOLS.
        for i in (0..count).chain(usize::try_from(overlay).ok()) {
            let base = &glyphs[i];
            let Some(records) = tex_metrics::dimensions(base.symbol) else {
                continue;
            };
            // Store one bank of optical designs per character. Each script
            // slot first points at its level, then back to the same bank.
            // The word immediately before the level indices is reserved
            // for newtxmath. A negative word before that marks a second
            // bank for Latin Modern. Older tables have a nonnegative
            // advance, correction or directory entry at that position.
            let latin = tex_metrics::lmodern(base.symbol);
            // Preserve the original bank offsets used by older readers.
            // The sentinel precedes the Latin Modern and newtx flags.
            if let Some(edges) = tex_metrics::edges(base.symbol) {
                // Accent selection compares unrounded advances. A 1/1000
                // em grid can put the same word on either side of two em.
                if let Some(advances) = tex_metrics::advances(base.symbol) {
                    directory.extend(
                        advances
                            .map(|fix| (f64::from(fix) * 1_000_000. / 1_048_576.).round() as i32),
                    );
                    directory.extend(tex_metrics::skew(base.symbol).unwrap_or_default());
                    directory.push(-3);
                }
                directory.extend(edges);
                directory.push(-2);
            }
            directory.extend([-i32::from(latin.is_some()), -1]);
            let bank = tex + directory.len() as i32;
            directory.extend([0, 1, 2]);
            let levels = if i < count { 3 } else { 1 };
            for level in 0..levels {
                let slot = match level {
                    0 => i,
                    _ => stack_data[6 + 2 * i + level - 1] as usize,
                };
                if directory[1 + slot] == 0 {
                    directory[1 + slot] = bank + level as i32;
                }
            }
            for record in records.into_iter().chain(latin.into_iter().flatten()) {
                directory.extend(record.map(|v| v.max(0)));
            }
        }
        extra.extend(stack_data);
        if matches_name(&face, "LatinModernMath-Regular") {
            optical_directory = Some(extra.len());
        }
        extra.extend(directory);
        let corners = append_corners(
            &glyphs,
            info.and_then(|i| i.kern_infos),
            &mut extra,
            em,
            fraction.len(),
        )?;
        // Keep the original corner directory pointer immediately before metrics.
        extra.extend([tex, stacks, horizontal, decoration, corners]);
        let metrics = fraction.len() + extra.len();
        extra[18 - fraction.len()] = i32::try_from(metrics).map_err(|_| "large MATH table")?;
        extra[19 - fraction.len()] =
            i32::try_from(metrics + 4 * glyphs.len()).map_err(|_| "large MATH table")?;
    }
    Ok(Table {
        optical_directory,
        script: None,
        bar_bounds: face
            .glyph_index('|')
            .and_then(|id| face.glyph_bounding_box(id))
            .filter(|b| b.x_max > b.x_min && b.y_max > b.y_min)
            .map(|b| [b.x_min, b.y_min, b.x_max, b.y_max].map(|v| f32::from(v) / em as f32)),
        constants: fraction,
        extra,
        glyphs,
    })
}

#[test]
fn overlaid_relations_measure_the_latex_box() {
    for i in 0..7 {
        let get = |c| tex_metrics::dimensions(c).unwrap()[i];
        assert_eq!(get('\u{338}'), [0, 694, 194, 0]);
        assert_eq!(get('≠'), [get('=')[0], 694, 194, 0]);
        assert_eq!(get('∉'), [get('∈')[0], get('/')[1], get('∈')[2], 0]);
    }
}

#[test]
fn ams_symbols_and_euler_follow_the_latex_size_ranges() {
    for symbol in ['□', '⊡', 'ℝ', '𝔞', '𝔙'] {
        let [_, six, seven, eight, nine, ten, twelve] = tex_metrics::dimensions(symbol).unwrap();
        assert_eq!(six, seven, "{symbol}");
        assert_eq!([eight, nine, twelve], [ten; 3], "{symbol}");
    }
    assert_eq!(tex_metrics::dimensions('□').unwrap()[3][1], 675);
    let digits = tex_metrics::dimensions('0').unwrap();
    assert_ne!(digits[3], digits[5]);
}

#[test]
fn normalize_font_units() {
    assert_eq!(thousandths(271, 1000), 271);
    assert_eq!(thousandths(1024, 2048), 500);
    assert_eq!(thousandths(128, 2048), 63);
    assert_eq!(thousandths(-128, 2048), -63);
    assert_eq!(thousandths(0, 2048), 0);
}
