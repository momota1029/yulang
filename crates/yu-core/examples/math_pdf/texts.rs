//! Shape literal text once for each available body face. Failure in a
//! face is local to that lookup, so unused alternatives require no glyphs.
use rustybuzz::ttf_parser::Face;
use std::collections::BTreeSet;
use yu_core::typeset::pdf::{FormulaShaper, FormulaText};

#[path = "texts/stock_sans.rs"]
mod stock_sans;

#[derive(Default)]
pub struct Texts {
    pub runs: Vec<(usize, String, FormulaText)>,
}

// The actual layout commands select the face at runtime. This check
// only makes the optional measurements available to a slide program.
pub(super) fn slide_math(source: &str) -> bool {
    (source.contains("slide-v1 ") || source.contains("std::mark::beamer::theme"))
        && (slide_sans(source) || slide_serif(source) || slide_termes(source))
}

fn slide_sans(source: &str) -> bool {
    source.contains("-sansmath ") || source.contains("\"sansmath\"")
}

fn slide_serif(source: &str) -> bool {
    source.contains("-serifmath ") || source.contains("\"serifmath\"")
}

fn slide_termes(source: &str) -> bool {
    source.contains("-termes ") || source.contains("\"termes\"")
}

// luaotfload adds 20 font units to an italic glyph's right overhang,
// clipped at zero. XeTeX uses just the advance of these text faces.
fn italic_correction(face: &Face, letter: char) -> Option<i32> {
    let id = face.glyph_index(letter)?;
    let edge = i32::from(face.glyph_bounding_box(id)?.x_max);
    let advance = i32::from(face.glyph_hor_advance(id)?);
    let em = i32::from(face.units_per_em());
    Some(((edge - advance + 20).max(0) * 1000 + em / 2) / em)
}

impl Texts {
    pub fn prepare<'a>(
        bodies: impl Iterator<Item = &'a [u8]>,
        args: &mut Vec<String>,
        strings: BTreeSet<String>,
    ) -> Self {
        Self::measure(
            bodies
                .enumerate()
                .map(|(i, bytes)| (i.to_string(), i, bytes)),
            args,
            strings,
            1000,
            false,
        )
    }

    // Small round and square fences in a bold math expression use OT1
    // bold roman. The optional optical designs are independent families.
    fn bold_fences(slots: &mut Vec<(String, usize)>, family: SlideFonts) {
        slots.push(("bx10".to_owned(), 3));
        slots.push(("bx12".to_owned(), 15));
        if let Some(i) = family.small_bold {
            slots.extend([("bx8".to_owned(), i), ("bx9".to_owned(), i + 1)]);
        }
        if let Some(i) = family.script_bold {
            slots.push(("bx7".to_owned(), i));
        }
    }

    // The prose slots of a jsclasses layout are assigned only after all
    // optional families have been identified. Give the formula engine stable
    // design names and store the actual PDF face with each measured run.
    pub fn prepare_flow(
        faces: &[impl AsRef<[u8]>],
        args: &mut Vec<String>,
        strings: BTreeSet<String>,
        source: &str,
    ) -> Self {
        let slides = args.first().is_some_and(|mode| mode == "--flow") && slide_math(source);
        let capitals = sans_math(source);
        let bold_fences = !slides && highlight_math(source);
        if (!strings.is_empty() || capitals || bold_fences)
            && !slides
            && !japanese_article(source)
            && ams_text(source)
            && faces.get(..7).is_some_and(has_roman)
        {
            // Keep the numeric slots for fallback and mixed-language
            // strings. The optional faces have stable design names even
            // in a partial installation or an embedded editor.
            let mut slots = vec![
                ("0".to_owned(), 0),
                ("1".to_owned(), 1),
                ("rm7".to_owned(), 6),
                ("rm8".to_owned(), 4),
                ("rm10".to_owned(), 2),
            ];
            if source.contains("infer(") || source.contains("class='infer'") {
                slots.push(("sc".to_owned(), 5));
            }
            if let Some(family) = extended_fonts(&faces[7..]) {
                slots.extend([("rm9".to_owned(), 13), ("rm12".to_owned(), 12)]);
                if bold_fences {
                    Self::bold_fences(&mut slots, family);
                }
                if let Some(first) = family.italic {
                    for (i, size) in [7, 8, 9, 10, 12].into_iter().enumerate() {
                        slots.push((format!("ti{size}"), first + i));
                    }
                }
                if let Some(slot) = family.tiny_roman {
                    slots.push(("rm5".to_owned(), slot));
                }
                if let Some(slot) = family.footnote_roman {
                    slots.push(("rm6".to_owned(), slot));
                }
                if sans_text(source) {
                    slots.extend([("2".to_owned(), 2), ("10".to_owned(), 10)]);
                }
                if capitals {
                    // OT1 has eleven upright Greek capitals which have no
                    // regular sans-serif counterpart in Unicode math.
                    for (design, slot) in [(8, 14), (9, 9), (10, 10), (12, 8)] {
                        slots.push((format!("sg{design}"), slot));
                    }
                }
            }
            return Self::measure(
                slots
                    .into_iter()
                    .map(|(name, i)| (name, i, faces[i].as_ref())),
                args,
                strings,
                1000,
                true,
            );
        }
        // English articles use numeric body slots in formula literals. A
        // styled change can include punctuation, brackets and operator
        // names. Measure the actual sans face without shaping every literal
        // in every optional display family.
        if !slides
            && !japanese_article(source)
            && sans_text(source)
            && faces.get(..7).is_some_and(has_roman)
            && extended_fonts(&faces[7..]).is_some()
        {
            return Self::measure(
                [0, 1, 2, 10]
                    .into_iter()
                    .map(|i| (i.to_string(), i, faces[i].as_ref())),
                args,
                strings,
                1000,
                false,
            );
        }
        if !slides && ((strings.is_empty() && !bold_fences) || !japanese_article(source)) {
            return Self::prepare(faces.iter().map(AsRef::as_ref), args, strings);
        }
        let scale = japanese_scale(source).unwrap_or(1000);
        let Some(extended) = faces
            .split_at_checked(7)
            .filter(|(roman, _)| has_roman(roman))
            .and_then(|(_, other)| extended_fonts(other))
        else {
            return Self::measure(
                faces
                    .iter()
                    .enumerate()
                    .map(|(i, bytes)| (i.to_string(), i, bytes.as_ref())),
                args,
                strings,
                scale,
                false,
            );
        };
        let mut slots = vec![("0".to_owned(), 0), ("1".to_owned(), 1)];
        if source.contains("infer(") || source.contains("class='infer'") {
            slots.push(("sc".to_owned(), 5));
        }
        if bold_fences {
            Self::bold_fences(&mut slots, extended);
        }
        let mixed = !slides && strings.iter().any(|s| mixed_text(s));
        if needs_roman(source)
            || mixed
            || !slides
                && strings.iter().any(|s| {
                    // A comma, a digit or a space can be the only text
                    // in a formula. Its face must not depend on another
                    // formula happening to contain a Latin letter.
                    !s.is_empty()
                        && (s.is_ascii()
                            || s.chars().any(char::is_alphabetic) && !s.chars().any(japanese))
                })
        {
            slots.extend([
                ("rm7".to_owned(), 6),
                ("rm8".to_owned(), 4),
                ("rm9".to_owned(), 13),
                ("rm10".to_owned(), 2),
                ("rm12".to_owned(), 12),
            ]);
        }
        // JS theorems, proof titles and emphasis can all set body 2. A standalone
        // \text{on } must use the same optical italic as a mixed run.
        // The renderer still selects the face locally for each occurrence.
        let italic = source.contains(r"\tex_italic[")
            || source.contains(r"\textit[")
            || !slides
                && (source.contains(r"\italic[")
                    || source.contains(r"\emph[")
                    || source.contains(r"\proof_title[")
                    || source.contains("newtheorem"));
        if (italic || mixed)
            && let Some(start) = extended.italic
        {
            // Enabling italic runs inside Japanese theorem text must not
            // switch independent upright labels or subscripts to italic.
            let prefix = if italic { "ti" } else { "js-ti" };
            for (i, size) in [7, 8, 9, 10, 12].into_iter().enumerate() {
                slots.push((format!("{prefix}{size}"), start + i));
            }
        }
        if source.contains(r"\tex_sans[") || source.contains(r"\sans_serif[") {
            slots.extend([("ss9".to_owned(), 9), ("ss10".to_owned(), 10)]);
        }
        if slides
            && slide_sans(source)
            && let Some(start) = extended.liberation
        {
            slots.push(("mi".to_owned(), start + 2));
        }
        // The stock Beamer theme uses separate OT1 alphabets for
        // operators and variables. The custom slide-v1 families above
        // keep their own variables even when both occur in one program.
        if slides && source.contains("\"sansmath\"") && source.contains("std::mark::beamer::theme")
        {
            slots.push(("bsb".to_owned(), 7));
            for (i, slot) in [14, 9, 10, 8, 11].into_iter().enumerate() {
                slots.push((format!("bss{i}"), slot));
                if let Some(start) = extended.sans_oblique {
                    slots.push((format!("bsi{i}"), start + i));
                }
            }
        }
        if slides
            && slide_serif(source)
            && let Some(start) = extended.italic
        {
            for (i, size) in [7, 8, 9, 10, 12].into_iter().enumerate() {
                slots.push((format!("mi{size}"), start + i));
            }
        }
        if slides
            && slide_termes(source)
            && let Some(start) = extended.termes
        {
            slots.push(("miT".to_owned(), start + 1));
        }
        Self::measure(
            slots
                .into_iter()
                .map(|(name, i)| (name, i, faces[i].as_ref())),
            args,
            strings,
            scale,
            !slides,
        )
    }

    // In math a script changes the design size and a subscript can
    // cancel a letter's italic correction. Keep all four dimensions
    // separate from the outline measured by the text shaper.
    fn stock_face(&mut self, name: &str, slot: usize, bytes: &[u8], entries: &mut Vec<String>) {
        let Ok(mut shaper) = FormulaShaper::new(bytes) else {
            return;
        };
        let mut add = |text: &str, [w, h, d, italic]: [i32; 4]| {
            let Ok(run) = shaper.measure(text) else {
                return;
            };
            entries.push(format!(
                "{name}:{text}<{} {w} {h} {d} {italic}",
                self.runs.len()
            ));
            self.runs.push((slot, text.to_owned(), run));
        };
        if name == "bsb" {
            for &(c, metrics) in stock_sans::BOLD {
                add(c, metrics);
            }
        } else if let [b'b', b's', b'i' | b's', design @ b'0'..=b'4'] = name.as_bytes() {
            let letters = if name.starts_with("bss") {
                stock_sans::UPRIGHT
            } else {
                stock_sans::SLANTED
            };
            let design = usize::from(*design - b'0');
            for (c, designs) in letters {
                add(c, designs[design]);
            }
        }
    }

    fn measure<'a>(
        bodies: impl Iterator<Item = (String, usize, &'a [u8])>,
        args: &mut Vec<String>,
        mut strings: BTreeSet<String>,
        scale: u16,
        tex_metrics: bool,
    ) -> Self {
        let mut result = Self::default();
        let mut latin = BTreeSet::new();
        let mut entries = if tex_metrics && scale != 1000 {
            mixed_literals(&mut strings, &mut latin)
        } else {
            Vec::new()
        };
        for (name, slot, bytes) in bodies {
            if name.starts_with("bs") {
                result.stock_face(&name, slot, bytes, &mut entries);
                continue;
            }
            // Formula variables are single Latin letters, independent
            // of the literal text strings found by the compiler.
            let alphabet;
            let variable = name
                .starts_with("mi")
                .then(|| Face::parse(bytes, 0).ok())
                .flatten();
            let values = if variable.is_some() {
                alphabet = ('A'..='Z')
                    .chain('a'..='z')
                    .map(|c| c.to_string())
                    .collect();
                &alphabet
            } else if name.starts_with("js-ti") {
                &latin
            } else if name.starts_with("bx") {
                alphabet = "()[]".chars().map(|c| c.to_string()).collect();
                &alphabet
            } else if name.starts_with("sg") {
                alphabet = "ΓΔΘΛΞΠΣΥΦΨΩ".chars().map(|c| c.to_string()).collect();
                &alphabet
            } else {
                &strings
            };
            if values.is_empty() {
                continue;
            }
            let Ok(mut shaper) = FormulaShaper::new(bytes) else {
                continue;
            };
            let family = name.strip_prefix("js-").unwrap_or(&name);
            let optical = tex_metrics
                .then(|| {
                    family
                        .strip_prefix("rm")
                        .or_else(|| family.strip_prefix("ti"))?
                        .parse::<u8>()
                        .ok()
                })
                .flatten();
            for text in values {
                let Ok(mut run) = shaper.measure(text) else {
                    continue;
                };
                // One shaping pass supplies both families. Only store the
                // alternative when a metric or a glyph position differs.
                let modern = optical.and_then(|design| {
                    let italic = family.starts_with("ti");
                    let modern = run.ams_metrics(text, design, italic, true);
                    if let Some(cm) = run.ams_metrics(text, design, italic, false) {
                        run = cm;
                    }
                    modern.filter(|m| {
                        (m.width, m.up, m.down) != (run.width, run.up, run.down)
                            || m.glyphs
                                .iter()
                                .zip(&run.glyphs)
                                .any(|(a, b)| a.x_advance != b.x_advance)
                    })
                });
                let key = text
                    .replace('&', "&amp;")
                    .replace('<', "&lt;")
                    .replace('>', "&gt;");
                // A raw '<' and a line break cannot occur in the XML token.
                let mut entry = format!(
                    "{name}:{key}<{} {} {} {}",
                    result.runs.len(),
                    run.width,
                    run.up,
                    run.down
                );
                // A Japanese-only run uses one zw per em. Retain the
                // original unsplit entry for other styles and fallbacks.
                if let Some(face) = &variable {
                    let correction = text.chars().next().and_then(|c| italic_correction(face, c));
                    entry.push(' ');
                    entry.push_str(&correction.unwrap_or(0).to_string());
                } else if scale != 1000 && slot < 2 && text.chars().all(japanese) {
                    entry.push(' ');
                    entry.push_str(&scale.to_string());
                    // In a pTeX text box the JFM gives the terminal mark
                    // half a zw, with no following inter-character glue.
                    // Reuse its full-size glyph and change only the advance.
                    if tex_metrics && slot == 0 && text.strip_suffix(JFM_STOPS) == Some("") {
                        entries.push(format!(
                            "js-stop:{key}<{} 500 {} {} {scale}",
                            result.runs.len(),
                            run.up,
                            run.down
                        ));
                    }
                }
                entries.push(entry);
                result.runs.push((slot, text.clone(), run));
                if let Some(other) = modern {
                    entries.push(format!(
                        "ec-{name}:{key}<{} {} {} {}",
                        result.runs.len(),
                        other.width,
                        other.up,
                        other.down
                    ));
                    result.runs.push((slot, text.clone(), other));
                }
            }
        }
        entries.sort_unstable_by(|a, b| {
            a.split_once('<')
                .unwrap()
                .0
                .cmp(b.split_once('<').unwrap().0)
        });
        if !entries.is_empty() {
            args.splice(1..1, ["--mtext".into(), entries.join("\n")]);
        }
        result
    }
}

// A literal tag is an argument of a document command. It only becomes
// a math text run if a formula references that equation. Computed strings
// and identifiers must never be evaluated here.
pub(super) fn reference_texts<'a>(
    sources: impl Iterator<Item = &'a str> + Clone,
    strings: &mut BTreeSet<String>,
) {
    // A Roman math word uses the optical faces and TeX's five f
    // ligatures. Keep the pool bounded even for a computed argument.
    let mut roman = BTreeSet::new();
    for source in sources.clone() {
        for tail in source.split("upright").skip(1) {
            let Some(tail) = tail.trim_start().strip_prefix('(') else {
                continue;
            };
            let word = tail.trim_start();
            if word.starts_with('\\') {
                roman.extend(('A'..='Z').chain('a'..='z').chain('0'..='9'));
                break;
            }
            roman.extend(word.chars().take_while(char::is_ascii_alphanumeric));
        }
    }
    if roman.contains(&'f') {
        strings.extend(["ff", "fi", "fl", "ffi", "ffl"].map(String::from));
    }
    strings.extend(roman.into_iter().map(|c| c.to_string()));
    // The named argument, when present, is a Boolean. Only measure
    // literal captions. A computed expression is never run by this scan.
    for tail in sources.clone().flat_map(|s| s.split(r"\mathlink").skip(1)) {
        let Some(tail) = tail.trim_start().strip_prefix('(') else {
            continue;
        };
        let mut fields = tail.splitn(5, '"');
        if let (Some(args), Some(_key), Some(sep), Some(caption), Some(end)) = (
            fields.next(),
            fields.next(),
            fields.next(),
            fields.next(),
            fields.next(),
        ) && !args.contains(['(', ')', '\n', '\r'])
            && sep.trim() == ","
            && end.trim_start().starts_with(')')
            && !caption.is_empty()
            && !caption.contains(['\\', '\n', '\r'])
        {
            strings.insert(caption.to_owned());
        }
    }
    if !sources
        .clone()
        .any(|s| s.contains(r"\eqnum") || s.contains(r"\refnum"))
    {
        return;
    }
    for tail in sources.flat_map(|s| s.split(r"\tag").skip(1)) {
        let tail = tail.strip_prefix("_plain").unwrap_or(tail).trim_start();
        if let Some(tail) = tail.strip_prefix('(')
            && let Some(tail) = tail.trim_start().strip_prefix('"')
            && let Some((label, rest)) = tail.split_once('"')
            && rest.trim_start().starts_with(')')
            && !label.is_empty()
            && !label.contains(['\\', '\n', '\r'])
        {
            strings.insert(label.to_owned());
            // \tag{通常B} uses a scaled Japanese body face followed by
            // the Latin math-size face. Provide the individual fullwidth
            // glyphs as well as the whole run for other templates.
            // A text star and a hyphen differ from their math operators.
            strings.extend(
                label
                    .chars()
                    .filter(|&c| japanese(c) || matches!(c, '*' | '-'))
                    .map(|c| c.to_string()),
            );
        }
    }
}

#[test]
fn upright_measurements_supply_roman_letters_and_ligatures() {
    let mut strings = BTreeSet::new();
    reference_texts(
        ["$upright(fi) upright (row2) upright(F)$"].into_iter(),
        &mut strings,
    );
    assert_eq!(
        strings.into_iter().collect::<Vec<_>>(),
        [
            "2", "F", "f", "ff", "ffi", "ffl", "fi", "fl", "i", "o", "r", "w"
        ]
    );
    let mut dynamic = BTreeSet::new();
    reference_texts(
        [r"my roman arg = '$upright(\arg;)$"].into_iter(),
        &mut dynamic,
    );
    assert_eq!(dynamic.len(), 67);
    assert!(dynamic.contains("Z") && dynamic.contains("7"));
}

#[test]
fn measured_reference_tags_are_literal_and_only_needed_inside_math() {
    let mut strings = BTreeSet::new();
    let tags = r#"\tag("通常B") \tag_plain( "A&B" ) \tag(variable) \tag("X" + suffix) \tag("A-*")"#;
    reference_texts([tags].into_iter(), &mut strings);
    assert!(strings.is_empty());
    reference_texts([r#"\eqnum("test")"#, tags].into_iter(), &mut strings);
    assert_eq!(
        strings,
        BTreeSet::from([
            "通常B".to_owned(),
            "A&B".to_owned(),
            "A-*".to_owned(),
            "-".to_owned(),
            "*".to_owned(),
            "通".to_owned(),
            "常".to_owned()
        ])
    );
}

pub(super) fn needs_roman(source: &str) -> bool {
    source.contains("op(\"")
        || source.contains("upright")
        || source.contains("limits(\"")
        || source.contains("xrightarrow(")
        || source.contains("xleftarrow(")
}

pub(super) fn sans_text(source: &str) -> bool {
    source.contains("sans_serif") || source.contains(r"\tex_sans[")
}

// A formula can need additional body fonts even without text literals.
pub(super) fn math_faces(source: &str) -> bool {
    sans_math(source) || highlight_math(source)
}

fn highlight_math(source: &str) -> bool {
    source.contains("highlight") || source.contains("mpadded data-yu=")
}

// The argument can come from a macro. A standalone formula need not
// contain any quoted text to request an optical Greek capital.
fn sans_math(source: &str) -> bool {
    ams_text(source) && (source.contains("sans") || source.contains("mathsf"))
}

pub(super) fn ams_text(source: &str) -> bool {
    source.contains("std::mark::ams::") || source.contains("amsart(")
}

fn japanese(c: char) -> bool {
    matches!(c, '\u{3000}'..='\u{30ff}' | '\u{3400}'..='\u{9fff}' | '\u{f900}'..='\u{faff}'
        | '\u{ff01}'..='\u{ff60}' | '\u{20000}'..='\u{323af}')
}

// In \text{ とする} the space itself is Roman. It must not switch
// the entire Japanese part from the class's zw to the larger text em.
fn mixed_text(text: &str) -> bool {
    text.chars().any(japanese) && text.bytes().any(|c| c.is_ascii_alphanumeric() || c == b' ')
}

const JFM_STOPS: [char; 4] = ['、', '，', '。', '．'];

// Split simple Japanese/Roman math text once per distinct literal. The
// regular pool supplies the glyphs for each part, including optical Roman
// sizes. Each descriptor records the inter-script gap and the face key.
fn mixed_literals(strings: &mut BTreeSet<String>, latin: &mut BTreeSet<String>) -> Vec<String> {
    let mut parts = BTreeSet::new();
    let mut entries = Vec::new();
    for text in strings.iter() {
        if !text.is_empty() && text.chars().all(|c| japanese(c) && c.is_alphabetic()) {
            entries.push(format!("js:{text}<kanji"));
            continue;
        }
        let body = text.strip_suffix(JFM_STOPS).unwrap_or(text);
        let stop = &text[body.len()..];
        if (stop.is_empty() && !mixed_text(text))
            || !body.chars().all(|c| {
                c.is_ascii_alphanumeric()
                    || matches!(c, ' ' | '-')
                    || japanese(c) && c.is_alphabetic()
            })
        {
            continue;
        }
        let mut runs = Vec::new();
        let mut rest = body;
        let mut previous_blank = true;
        while let Some(first) = rest.chars().next() {
            let east = japanese(first);
            let at = rest.find(|c| japanese(c) != east).unwrap_or(rest.len());
            let (run, tail) = rest.split_at(at);
            let gap = if previous_blank || first == ' ' {
                0
            } else {
                250
            };
            let face = if east { "0" } else { "rm" };
            runs.push(format!("{gap}:{face}:{run}"));
            if east {
                parts.insert(run.to_owned());
            } else {
                latin.insert(run.to_owned());
            }
            previous_blank = run.ends_with(' ');
            rest = tail;
        }
        if !stop.is_empty() {
            // The mark does not trigger xkanjiskip on either side.
            runs.push(format!("0:js-stop:{stop}"));
            parts.insert(stop.to_owned());
        }
        entries.push(format!("js:{text}<{}", runs.join("\t")));
    }
    strings.extend(parts);
    strings.extend(latin.iter().cloned());
    entries
}

// The generated js-v1 header contains physical em and zw lengths.
// bxjsclasses may override the usual 0.92469 Japanese scale.
pub(super) fn japanese_article(source: &str) -> bool {
    source.contains("js-v1 class=") || source.contains("use std::mark::js::")
}

fn japanese_scale(source: &str) -> Option<u16> {
    if source.contains("use std::mark::js::") {
        return Some(925);
    }
    let (_, layout) = source.split_once("js-v1 class=")?;
    let length = |prefix: &str| {
        layout
            .split_ascii_whitespace()
            .take(4)
            .find_map(|word| word.strip_prefix(prefix))?
            .parse::<f64>()
            .ok()
            .filter(|v| v.is_finite() && *v > 0.)
    };
    let ratio = (1000. * length("zw=")? / length("em=")?).round();
    (600.0..=1400.0).contains(&ratio).then_some(ratio as u16)
}

// Plain Japanese manuscripts usually need only the first two fonts.
// Names can contain letters absent from those faces (e.g. Erdős).
pub(super) fn extra_latin(text: &str) -> bool {
    use unicode_script::{Script, UnicodeScript};
    text.chars().any(|c| {
        !c.is_ascii()
            && c.is_alphabetic()
            && !matches!(c, 'Ａ'..='Ｚ' | 'ａ'..='ｚ')
            && c.script() == Script::Latin
    })
}

pub(super) fn english_article(commands: &str) -> bool {
    commands.lines().next() == Some("english-article")
}

// Only the layout field can request Latin Modern. A running head or
// ordinary text may contain the same word. Do not infer it from language.
pub(super) fn grid_roman(commands: &str) -> bool {
    commands
        .lines()
        .find_map(|s| s.strip_prefix("paper "))
        .and_then(|p| p.split_once('\t'))
        .is_some_and(|(spec, _)| {
            spec.contains(" grid ") && spec.split_ascii_whitespace().any(|s| s == "lmodern")
        })
}

// The order is shared by native publishers, the editor and the Wasm
// constructor extension. Seven user-supplied faces need not be this set.
pub(super) const ROMAN: [(&str, &str); 5] = [
    ("lmroman10-regular.otf", "LMRoman10-Regular"),
    ("lmroman10-bold.otf", "LMRoman10-Bold"),
    ("lmroman8-regular.otf", "LMRoman8-Regular"),
    ("lmromancaps10-regular.otf", "LMRomanCaps10-Regular"),
    ("lmroman7-regular.otf", "LMRoman7-Regular"),
];

pub(super) const JAPANESE: [(&str, &str); 10] = [
    ("lmsans10-bold.otf", "LMSans10-Bold"),
    ("lmsans12-regular.otf", "LMSans12-Regular"),
    ("lmsans9-regular.otf", "LMSans9-Regular"),
    ("lmsans10-regular.otf", "LMSans10-Regular"),
    ("lmsans17-regular.otf", "LMSans17-Regular"),
    ("lmroman12-regular.otf", "LMRoman12-Regular"),
    ("lmroman9-regular.otf", "LMRoman9-Regular"),
    ("lmsans8-regular.otf", "LMSans8-Regular"),
    ("lmroman12-bold.otf", "LMRoman12-Bold"),
    ("lmroman17-regular.otf", "LMRoman17-Regular"),
];

pub(super) const IPA: [(&str, &str); 2] =
    [("ipaexm.ttf", "IPAexMincho"), ("ipaexg.ttf", "IPAexGothic")];

pub(super) const SLIDES: [(&str, &str); 5] = [
    ("HaranoAjiGothic-Bold.otf", "HaranoAjiGothic-Bold"),
    ("texgyreheros-regular.otf", "TeXGyreHeros-Regular"),
    ("texgyreheros-bold.otf", "TeXGyreHeros-Bold"),
    ("texgyreheros-italic.otf", "TeXGyreHeros-Italic"),
    ("texgyreheros-bolditalic.otf", "TeXGyreHeros-BoldItalic"),
];

pub(super) const LIBERATION: [(&str, &str); 4] = [
    ("LiberationSans-Regular.ttf", "LiberationSans"),
    ("LiberationSans-Bold.ttf", "LiberationSans-Bold"),
    ("LiberationSans-Italic.ttf", "LiberationSans-Italic"),
    ("LiberationSans-BoldItalic.ttf", "LiberationSans-BoldItalic"),
];
pub(super) const SYMBOLS: [(&str, &str); 1] =
    [("FuzukueSymbols-Regular.otf", "FuzukueSymbols-Regular")];
pub(super) const ITALIC: [(&str, &str); 5] = [
    ("lmroman7-italic.otf", "LMRoman7-Italic"),
    ("lmroman8-italic.otf", "LMRoman8-Italic"),
    ("lmroman9-italic.otf", "LMRoman9-Italic"),
    ("lmroman10-italic.otf", "LMRoman10-Italic"),
    ("lmroman12-italic.otf", "LMRoman12-Italic"),
];
// These two fonts are also useful for literal math characters in prose.
const MATH_TEXT: [(&str, &str); 2] = [
    ("latinmodern-math.otf", "LatinModernMath-Regular"),
    ("STIXTwoMath-Regular.otf", "STIXTwoMath-Regular"),
];
const REGULAR: [(&str, &str); 1] = [("HaranoAjiGothic-Regular.otf", "HaranoAjiGothic-Regular")];
// Append new optional families so older native and Wasm font lists
// retain every existing slot. Keep each design family in ascending order.
const MONO: [(&str, &str); 4] = [
    ("lmmono8-regular.otf", "LMMono8-Regular"),
    ("lmmono9-regular.otf", "LMMono9-Regular"),
    ("lmmono10-regular.otf", "LMMono10-Regular"),
    ("lmmono12-regular.otf", "LMMono12-Regular"),
];
const SANS_OBLIQUE: [(&str, &str); 5] = [
    ("lmsans8-oblique.otf", "LMSans8-Oblique"),
    ("lmsans9-oblique.otf", "LMSans9-Oblique"),
    ("lmsans10-oblique.otf", "LMSans10-Oblique"),
    ("lmsans12-oblique.otf", "LMSans12-Oblique"),
    ("lmsans17-oblique.otf", "LMSans17-Oblique"),
];
const TERMES: [(&str, &str); 2] = [
    ("texgyretermes-regular.otf", "TeXGyreTermes-Regular"),
    ("texgyretermes-italic.otf", "TeXGyreTermes-Italic"),
];
const TINY_ROMAN: [(&str, &str); 1] = [("lmroman5-regular.otf", "LMRoman5-Regular")];
const FOOTNOTE_ROMAN: [(&str, &str); 1] = [("lmroman6-regular.otf", "LMRoman6-Regular")];
const SMALL_BOLD: [(&str, &str); 2] = [
    ("lmroman8-bold.otf", "LMRoman8-Bold"),
    ("lmroman9-bold.otf", "LMRoman9-Bold"),
];
// Keep the 7pt bold design independent of the 8/9pt family so older
// bundles still expose both of their original sizes.
const SCRIPT_BOLD: [(&str, &str); 1] = [("lmroman7-bold.otf", "LMRoman7-Bold")];
pub(super) const OPTIONAL: [&[(&str, &str)]; 14] = [
    &IPA,
    &SLIDES,
    &LIBERATION,
    &SYMBOLS,
    &ITALIC,
    &REGULAR,
    &MATH_TEXT,
    &MONO,
    &SANS_OBLIQUE,
    &TERMES,
    &TINY_ROMAN,
    &FOOTNOTE_ROMAN,
    &SMALL_BOLD,
    &SCRIPT_BOLD,
];
use yu_core::typeset::pdf::mixed::SlideFonts;

pub(super) fn extended_fonts(faces: &[impl AsRef<[u8]>]) -> Option<SlideFonts> {
    if faces.len() < JAPANESE.len() || !matches_family(&faces[..JAPANESE.len()], &JAPANESE) {
        return None;
    }
    let mut index = JAPANESE.len();
    let [
        ipa,
        heros,
        liberation,
        symbols,
        italic,
        gothic_regular,
        latin_math,
        mono,
        sans_oblique,
        termes,
        tiny_roman,
        footnote_roman,
        small_bold,
        script_bold,
    ] = OPTIONAL.map(|family| {
        let fonts = faces.get(index..index + family.len())?;
        if !matches_family(fonts, family) {
            return None;
        }
        let slot = 7 + index;
        index += family.len();
        Some(slot)
    });
    (index == faces.len()).then_some(SlideFonts {
        extra: true,
        ipa: ipa.is_some(),
        heros,
        gothic_regular,
        liberation,
        symbols,
        math_bullet: latin_math.map(|slot| (slot, super::measure::bullet_advances())),
        italic,
        sans_oblique,
        termes,
        tiny_roman,
        footnote_roman,
        small_bold,
        script_bold,
        mono: mono.map(yu_core::typeset::pdf::mixed::Typewriter),
    })
}

// Only the 10pt class fits the basic set (cmr10, cmbx10, cmr8, cmr7).
// Other sizes also need the optical title, author, and folio designs.
// Only inspect the numeric header, never a running title or a text run.
fn optical_body(line: &str) -> bool {
    // A table can switch the text size of every cell without emitting
    // a separate style command. Preserve its optical face on resize.
    if line.starts_with("layout table measured ") || line.starts_with("layout tabular ") {
        return true;
    }
    if let Some(style) = line.strip_prefix("style ") {
        return matches!(
            style,
            "0 5" | "0 6" | "0 9" | "0 12" | "1 7" | "1 8" | "1 9" | "1 12"
        );
    }
    let Some(header) = line
        .strip_prefix("paper ")
        .and_then(|s| s.split('\t').next())
    else {
        return false;
    };
    matches!(
        header
            .split_once(" grid ")
            .and_then(|(_, v)| v.split_whitespace().next()),
        Some("8" | "9" | "11" | "12")
    )
}

pub(super) fn extended(commands: &str) -> bool {
    let article = english_article(commands);
    let mut subsection = false;
    commands.lines().any(|s| {
        // A run-in subsection selects the bold face in the host even
        // for a plain style. The basic set has CMR7/8 but no CMBX7/8.
        if let Some(role) = s.strip_prefix("article-part ") {
            subsection = role == "subsection";
        }
        (article
            && (optical_body(s)
                // A 10pt article can require the CM outlines even
                // when none of its prose uses the extra families.
                || s.starts_with("sized 0 ")
                || (subsection && matches!(s, "style 0 7" | "style 0 8"))
                || s.starts_with("mtext ")
                || s.starts_with("style 2 ")
                || s.starts_with("style 10 ")
                || s.starts_with("article-part subject ")
                || matches!(
                    s,
                    "article-part subsubsection"
                        | "article-part date"
                        | "article-part email"
                        | "article-part keywords"
                )))
            || s.starts_with("style mono ")
            || s.starts_with("style typewriter ")
            || s.starts_with("layout js-v1 ")
            || s.starts_with("layout slide-v1 ")
            || s.starts_with("layout beamer-v1 ")
    })
}

pub(super) fn has_roman(bodies: &[impl AsRef<[u8]>]) -> bool {
    bodies.len() == 2 + ROMAN.len() && roman_faces(&bodies[2..])
}

pub(super) fn roman_faces(faces: &[impl AsRef<[u8]>]) -> bool {
    matches_family(faces, &ROMAN)
}

pub(super) fn matches_family(faces: &[impl AsRef<[u8]>], names: &[(&str, &str)]) -> bool {
    faces.len() == names.len()
        && faces
            .iter()
            .zip(names.iter().copied())
            .all(|(data, (_, expected))| {
                let Ok(face) = Face::parse(data.as_ref(), 0) else {
                    return false;
                };
                super::measure::matches_name(&face, expected)
            })
}

#[cfg(test)]
mod tests {
    #[test]
    fn ordinary_slide_faces_and_missing_optional_fonts_leave_math_alone() {
        assert!(!super::slide_math("slide-v1 ipa 11000"));
        assert!(!super::slide_math("slide-v1 ja-latin 10000"));
        assert!(super::slide_math("slide-v1 ja-latin-sansmath 10000"));
        assert!(super::slide_math("slide-v1 full-heros-termes 10000"));
        assert!(super::slide_math(
            "use std::mark::beamer::theme::*\nbeamer(font=slide_font(math=\"sansmath\"), manuscript::get())"
        ));
        assert!(super::slide_math(
            "use std::mark::beamer::theme::*\nbeamer(font=slide_font(math=\"serifmath\"), manuscript::get())"
        ));
        let mut args = vec!["--flow".into(), "symbols".into()];
        let texts = super::Texts::prepare_flow(
            &[b"font"; 2],
            &mut args,
            Default::default(),
            "slide-v1 ipa-sansmath 11000",
        );
        assert_eq!(args, ["--flow", "symbols"]);
        assert!(texts.runs.is_empty());
    }

    #[test]
    #[ignore = "requires YUMARK_FONTS including Liberation Sans"]
    fn only_flowing_slides_measure_the_variable_alphabet() {
        let dir = std::path::PathBuf::from(std::env::var_os("YUMARK_FONTS").unwrap());
        let mut faces = vec![Vec::new(), Vec::new()];
        faces.extend(
            super::ROMAN
                .into_iter()
                .chain(super::JAPANESE)
                .chain(super::LIBERATION)
                .map(|(name, _)| std::fs::read(dir.join(name)).unwrap()),
        );
        let source = "slide-v1 ipa-sansmath 11000";
        let mut args = vec!["--flow".to_owned()];
        let texts = super::Texts::prepare_flow(&faces, &mut args, Default::default(), source);
        assert_eq!(texts.runs.len(), 52);
        assert_eq!(args[1], "--mtext");
        assert!(args[2].contains("mi:x<"));
        assert!(
            texts
                .runs
                .iter()
                .all(|(slot, _, _)| *slot == faces.len() - 2)
        );
        for (mode, tag) in [("--layout", source), ("--flow", "slide-v1 ipa 11000")] {
            let mut args = vec![mode.to_owned()];
            let texts = super::Texts::prepare_flow(&faces, &mut args, Default::default(), tag);
            assert_eq!(args, [mode]);
            assert!(texts.runs.is_empty());
        }
    }

    #[test]
    #[ignore = "requires YUMARK_FONTS including the Latin Modern Sans optical faces"]
    fn stock_beamer_uses_ot1_operators_and_oblique_variables_without_liberation() {
        let dir = std::path::PathBuf::from(std::env::var_os("YUMARK_FONTS").unwrap());
        let mut faces = vec![Vec::new(), Vec::new()];
        faces.extend(
            super::ROMAN
                .into_iter()
                .chain(super::JAPANESE)
                .chain(super::SANS_OBLIQUE)
                .map(|(name, _)| std::fs::read(dir.join(name)).unwrap()),
        );
        let mut args = vec!["--flow".to_owned()];
        let source = "use std::mark::beamer::theme::*\nbeamer(classic=true, font=slide_font(math=\"sansmath\"), manuscript::get())";
        let texts = super::Texts::prepare_flow(&faces, &mut args, Default::default(), source);
        let metric = |key: &str| {
            let record = args[2].lines().find_map(|l| l.strip_prefix(key)).unwrap();
            let (i, value) = record.split_once(' ').unwrap();
            (texts.runs[i.parse::<usize>().unwrap()].0, value)
        };
        assert_eq!(metric("bsi2:x<"), (19, "461 444 0 92"));
        assert_eq!(metric("bsi0:j<"), (17, "283 685 194 92"));
        assert_eq!(metric("bss2:=<"), (10, "778 370 -130 0"));
        assert_eq!(metric("bss0:Γ<").0, 14);
        assert_eq!(metric("bsb:C<").0, 7);
        assert_eq!(metric("bsi2:ffi<").0, 19);
        assert!(!args[2].contains("mi:x<"));
    }

    #[test]
    #[ignore = "requires YUMARK_FONTS including the Roman optical faces"]
    fn ams_math_text_resolves_available_optical_sizes_and_tfm_depths() {
        let dir = std::path::PathBuf::from(std::env::var_os("YUMARK_FONTS").unwrap());
        let mut faces = vec![Vec::new(), Vec::new()];
        faces.extend(super::ROMAN.map(|(name, _)| std::fs::read(dir.join(name)).unwrap()));
        let source = "use std::mark::ams::article::*\namsart(manuscript::get())";
        let read = |faces: &[Vec<u8>]| {
            let mut args = vec!["--flow".to_owned(), "symbols".to_owned()];
            let strings = ["abc".to_owned(), "y".to_owned()].into_iter().collect();
            let texts = super::Texts::prepare_flow(faces, &mut args, strings, source);
            assert_eq!(args[1], "--mtext");
            assert!(args[2].contains("rm10:abc<"));
            assert!(args[2].contains("ec-rm10:abc<"));
            assert!(args[2].contains("rm8:y<"));
            assert!(texts.runs.iter().all(|(slot, _, _)| *slot < faces.len()));
            let roman = |s: &str| {
                &texts
                    .runs
                    .iter()
                    .find(|(slot, text, _)| *slot == 2 && text == s)
                    .unwrap()
                    .2
            };
            assert_eq!((roman("abc").up, roman("abc").down), (694, 0));
            assert_eq!(roman("y").down, 194);
            args.remove(2)
        };
        let plain = read(&faces);
        assert!(!plain.contains("ti8:") && !plain.contains("rm9:"));
        faces.extend(
            super::JAPANESE
                .into_iter()
                .chain(super::ITALIC)
                .map(|(name, _)| std::fs::read(dir.join(name)).unwrap()),
        );
        let extended = read(&faces);
        assert!(extended.contains("ti8:y<") && extended.contains("rm9:abc<"));
    }

    #[test]
    #[ignore = "requires YUMARK_FONTS including the Latin Modern Sans optical faces"]
    fn sans_greek_capitals_use_the_available_optical_faces_without_prose_literals() {
        let dir = std::path::PathBuf::from(std::env::var_os("YUMARK_FONTS").unwrap());
        let mut faces = vec![Vec::new(), Vec::new()];
        faces.extend(super::ROMAN.map(|(name, _)| std::fs::read(dir.join(name)).unwrap()));
        let prepare = |faces: &[Vec<u8>], formula: &str| {
            let mut args = vec!["--flow".to_owned(), "symbols".to_owned()];
            let source = format!("amsart(manuscript::get())\n...\n$ {formula} $");
            super::Texts::prepare_flow(faces, &mut args, Default::default(), &source)
        };
        assert!(prepare(&faces, "sans(x+Gamma)").runs.is_empty());
        faces.extend(super::JAPANESE.map(|(name, _)| std::fs::read(dir.join(name)).unwrap()));
        assert!(prepare(&faces, "Gamma").runs.is_empty());
        for formula in ["sans(x+Gamma)", "mathsf(Gamma_i)"] {
            let texts = prepare(&faces, formula);
            assert_eq!(texts.runs.len(), 44);
            for slot in [8, 9, 10, 14] {
                assert!(texts.runs.iter().any(|(i, s, _)| *i == slot && s == "Γ"));
            }
        }
    }

    #[test]
    #[ignore = "requires YUMARK_FONTS including the Roman bold designs"]
    fn bold_fences_without_literals_use_only_installed_designs() {
        let dir = std::path::PathBuf::from(std::env::var_os("YUMARK_FONTS").unwrap());
        let mut faces = vec![Vec::new(), Vec::new()];
        faces.extend(super::ROMAN.map(|(name, _)| std::fs::read(dir.join(name)).unwrap()));
        let source = "use std::mark::js::*\nmy focus arg = highlight {heavy:true} arg";
        assert!(super::math_faces(source));
        let prepare = |faces: &[Vec<u8>]| {
            let mut args = vec!["--flow".to_owned(), "symbols".to_owned()];
            super::Texts::prepare_flow(faces, &mut args, Default::default(), source)
        };
        assert!(prepare(&faces).runs.is_empty());
        faces.extend(super::JAPANESE.map(|(name, _)| std::fs::read(dir.join(name)).unwrap()));
        let basic = prepare(&faces);
        assert_eq!(basic.runs.len(), 8);
        assert!(basic.runs.iter().any(|(i, s, _)| *i == 3 && s == "("));
        assert!(basic.runs.iter().any(|(i, s, _)| *i == 15 && s == "]"));
        faces.extend(super::SCRIPT_BOLD.map(|(name, _)| std::fs::read(dir.join(name)).unwrap()));
        let with_script = prepare(&faces);
        assert_eq!(with_script.runs.len(), 12);
        assert!(
            with_script
                .runs
                .iter()
                .any(|(i, s, _)| *i == 17 && s == "[")
        );
    }

    #[test]
    fn only_the_class_header_enables_optional_fonts() {
        assert!(super::english_article(
            "english-article\nlanguage-start en\n"
        ));
        assert!(!super::english_article("language-start en\n"));
        assert!(!super::english_article("paragraph\ntext english-article\n"));
        assert!(super::extended("paragraph\nstyle mono 10\ntext path\n"));
        assert!(super::extended(
            "paragraph\nstyle typewriter 10\ntext path\n"
        ));
        assert!(!super::extended("paragraph\ntext style mono 10\n"));
        assert!(super::extended("english-article\nmtext 3 700\n"));
        assert!(super::extended("english-article\nsized 0 15 700\n"));
        assert!(!super::extended("english-article\ntext sized 0 15 700\n"));
        assert!(!super::extended("paragraph\nsized 0 15 700\n"));
        assert!(!super::extended("paragraph\ntext mtext 3 700\n"));
        for size in [7, 8] {
            let heading = "english-article\narticle-part subsection\n";
            assert!(super::extended(&format!("{heading}style 0 {size}\n")));
            assert!(!super::extended(&format!(
                "{heading}style 0 10\narticle-part run-in\nstyle 0 {size}\n"
            )));
        }
        for size in [8, 9, 10, 11, 12] {
            let paper = format!(
                "paper 612 792 126 110 126 100 12 1 true false running grid {size} 840 359 582 false\tnone\tfixed grid 9 label\t\t\n"
            );
            assert!(!super::extended(&paper));
            assert_eq!(
                super::extended(&format!("english-article\n{paper}")),
                size != 10
            );
        }
    }

    #[test]
    fn roman_in_a_grid_is_an_independent_paper_setting() {
        assert!(super::grid_roman(
            "paper 10 grid 2 breaks tex yumark lmodern\tnone\n"
        ));
        assert!(!super::grid_roman(
            "language-start en\npaper 10 grid 2\tfixed lmodern\ntext lmodern"
        ));
        assert!(!super::grid_roman("text paper 10 grid 2 lmodern\tnone"));
    }

    #[test]
    fn mixed_formula_runs_keep_explicit_blanks_and_omit_a_second_gap() {
        let mut strings = [
            " はBorelで ",
            "条件 A",
            "日本語",
            "text",
            "数式<test",
            " 条件 ",
            "上 下",
        ]
        .map(str::to_owned)
        .into_iter()
        .collect();
        let mut latin = std::collections::BTreeSet::new();
        let runs = super::mixed_literals(&mut strings, &mut latin);
        assert_eq!(latin, [" ", " A", "Borel"].map(str::to_owned).into());
        assert_eq!(
            runs,
            [
                "js: はBorelで <0:rm: \t0:0:は\t250:rm:Borel\t250:0:で\t0:rm: ",
                "js: 条件 <0:rm: \t0:0:条件\t0:rm: ",
                "js:上 下<0:0:上\t0:rm: \t0:0:下",
                "js:日本語<kanji",
                "js:条件 A<0:0:条件\t0:rm: A",
            ]
        );
        assert!(strings.contains("Borel") && strings.contains("は") && strings.contains(" A"));
    }

    #[test]
    fn japanese_terminal_marks_end_inter_script_spacing() {
        for stop in super::JFM_STOPS {
            let mut strings = [format!("和ABCあ{stop}"), format!("あ{stop}い")].into();
            let mut latin = Default::default();
            let runs = super::mixed_literals(&mut strings, &mut latin);
            assert_eq!(
                runs,
                [format!(
                    "js:和ABCあ{stop}<0:0:和\t250:rm:ABC\t250:0:あ\t0:js-stop:{stop}"
                )]
            );
            assert!(strings.contains(&stop.to_string()) && latin.contains("ABC"));
        }
    }

    #[test]
    #[ignore = "requires YUMARK_FONTS with a Japanese text face"]
    fn terminal_punctuation_keeps_the_full_glyph_at_half_zw() {
        let dir = std::path::PathBuf::from(std::env::var_os("YUMARK_FONTS").unwrap());
        let face = std::fs::read(dir.join("HaranoAjiMincho-Regular.otf")).unwrap();
        let mut args = vec!["--flow".to_owned()];
        let texts = super::Texts::measure(
            [("0".to_owned(), 0, face.as_slice())].into_iter(),
            &mut args,
            ["和語，".to_owned()].into(),
            925,
            true,
        );
        let comma = texts
            .runs
            .iter()
            .position(|(_, text, _)| text == "，")
            .unwrap();
        assert!(args[2].contains(&format!("0:，<{comma} 1000 ")));
        assert!(args[2].contains(&format!("js-stop:，<{comma} 500 ")));
        assert!(args[2].contains("js:和語，<0:0:和語\t0:js-stop:，"));
    }

    #[test]
    #[ignore = "requires YUMARK_FONTS with jsclasses optical faces"]
    fn punctuation_alone_requests_roman_metrics_in_japanese_math() {
        let dir = std::path::PathBuf::from(std::env::var_os("YUMARK_FONTS").unwrap());
        let mut faces = vec![Vec::new(), Vec::new()];
        faces.extend(
            super::ROMAN
                .into_iter()
                .chain(super::JAPANESE)
                .map(|(name, _)| std::fs::read(dir.join(name)).unwrap()),
        );
        for text in [",", "2", " "] {
            let mut args = vec!["--flow".to_owned()];
            let strings = [text.to_owned()].into_iter().collect();
            super::Texts::prepare_flow(&faces, &mut args, strings, "use std::mark::js::*");
            assert!(args[2].contains(&format!("rm10:{text}<")), "{}", args[2]);
        }
    }

    #[test]
    fn formula_text_uses_the_class_scale_for_japanese() {
        use super::{japanese, japanese_scale};
        assert_eq!(
            japanese_scale("js-v1 class=article unit=10 em=9.96264 zw=9.212354 leading=15"),
            Some(925)
        );
        assert_eq!(
            japanese_scale("js-v1 class=book unit=10 em=10 zw=11"),
            Some(1100)
        );
        assert_eq!(japanese_scale("js-v1 class=book unit=10 em=0 zw=9"), None);
        assert_eq!(
            japanese_scale("js-v1 class=book unit=10 em=10 zw=999"),
            None
        );
        assert!("あの条件".chars().all(japanese));
        assert!(!"Case二".chars().all(japanese));
    }

    #[test]
    fn arbitrary_extra_faces_are_not_roman() {
        assert!(!super::has_roman(&[b"font"; 2]));
        assert!(!super::has_roman(&[b"font"; 7]));
    }
}
