//! A fixed-width phrase. A measured pair of spaces keeps links, text,
//! inline formulas and editing positions in the original paragraph.
use super::{Content, Error, Flex, Glue, Glyphs, Paragraph, typeset};

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Unit {
    Bp,
    Em,
    Line,
}
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Side {
    Left,
    Center,
    Right,
    Spread,
}
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Spec {
    pub width: f32,
    pub unit: Unit,
    pub side: Side,
}
impl Spec {
    pub fn parse(spec: &str) -> Result<Self, &'static str> {
        let mut fields = spec.split_ascii_whitespace();
        let (unit, limit) = match fields.next() {
            Some("bp") => (Unit::Bp, 4096.),
            Some("em") => (Unit::Em, 256.),
            Some("line") => (Unit::Line, 2.),
            _ => return Err("unknown text box unit"),
        };
        let width = fields
            .next()
            .and_then(|s| s.parse::<f32>().ok())
            .filter(|v| (0.0..=limit).contains(v))
            .ok_or("invalid text box width")?;
        let side = match fields.next() {
            Some("left") => Side::Left,
            Some("center") => Side::Center,
            Some("right") => Side::Right,
            Some("spread") => Side::Spread,
            _ => return Err("unknown text box alignment"),
        };
        if fields.next().is_some() {
            return Err("too many text box arguments");
        }
        Ok(Self { unit, width, side })
    }
}
#[derive(Clone, PartialEq)]
pub(super) struct Bounds {
    spec: Spec,
    start: usize,
    end: Option<usize>,
}
const RIGID: Flex = Flex {
    order: 0,
    weight: 1,
    limit: Some(0),
};
impl Paragraph {
    pub fn text_box(&mut self, spec: &str, size: Option<f32>) -> Result<(), &'static str> {
        let at = self.glues.len();
        if spec == "end" {
            let bounds = self
                .text_boxes
                .iter_mut()
                .rev()
                .find(|b| b.end.is_none())
                .ok_or("no text box to close")?;
            bounds.end = Some(at);
        } else {
            if self.text_boxes.len() >= 1024 {
                return Err("too many text boxes");
            }
            self.text_boxes.push(Bounds {
                spec: Spec::parse(spec)?,
                start: at,
                end: None,
            });
        }
        self.glue(
            Glue {
                width: 0,
                stretch: RIGID,
                shrink: RIGID,
                keep: true,
            },
            size,
        );
        Ok(())
    }
}

pub(super) fn place(
    p: &Paragraph,
    g: &Glyphs,
    pieces: &mut Vec<typeset::Piece>,
    em: impl Fn(usize) -> f64,
    scale: f32,
    width: u32,
) -> Result<Paragraph, Error> {
    let mut resolved = p.clone();
    let mut slots = vec![];
    for run in &p.runs {
        if let Content::Glue(_) = run.content {
            let i = g.boundary(run.start).ok_or(Error::Geometry)?;
            slots.push((run.start, i, em(i)));
        }
    }
    let mut closed = Vec::new();
    // Inner boxes already have their final advances when measuring
    // an outer one. Mark the surrounding phrase as a single word.
    for bounds in p.text_boxes.iter().rev() {
        let spec = bounds.spec;
        let end = bounds
            .end
            .ok_or_else(|| Error::Furniture("unclosed text box".into()))?;
        let (start_byte, a, first_em) = slots[bounds.start];
        let (end_byte, b, last_em) = slots[end];
        // The first list marker following an AMS heading is right
        // aligned in the same margin as its siblings, less \labelsep.
        let label = p
            .composition
            .item_label
            .filter(|(end, _)| *end == end_byte + '\u{fffc}'.len_utf8());
        let length = if let Some((_, sep)) = label {
            let left = p
                .article_list
                .as_ref()
                .map(|list| list.left)
                .or(p.composition.side)
                .unwrap_or(0.);
            // Plain Markdown lists already reserve a marker inset.
            // Their label ends one separator to the left of that inset.
            f64::from(left - sep) / f64::from(scale)
        } else if let Some(list) = &p.article_list
            && end_byte + '\u{fffc}'.len_utf8() == p.composition.inline_label_end
        {
            f64::from((list.left - 5. * (72. / 72.27)).max(0.)) / f64::from(scale)
        } else {
            f64::from(spec.width)
                * match spec.unit {
                    Unit::Bp => 1. / f64::from(scale),
                    Unit::Em => first_em,
                    Unit::Line => f64::from(width),
                }
        };
        let mut natural = (g.position(b) - g.position(a + 1)) as f64;
        for (glue, (_, _, unit)) in resolved
            .glues
            .iter()
            .zip(&slots)
            .take(end)
            .skip(bounds.start + 1)
        {
            natural += f64::from(glue.width) * unit / 1000.;
        }
        // Preserve the entire text even if the author supplied too
        // little space. Do not scale or truncate the text to force a fit.
        let space = (length - natural).max(0.);
        if label.is_some() && start_byte == 0 && natural > length {
            // The default \makelabel uses \hss\llap, so a long
            // marker must not move the text or change its measure.
            resolved.composition.label_overhang = Some((bounds.start, natural - length));
        }
        let left = match spec.side {
            Side::Left | Side::Spread => 0.,
            Side::Right => space,
            Side::Center => space / 2.,
        };
        resolved.glues[bounds.start].width = (1000. * left / first_em).round() as u32;
        let gap = label.map_or(0., |(_, sep)| f64::from(sep / scale));
        resolved.glues[end].width = (1000. * (space - left + gap) / last_em).round() as u32;
        while closed.last().is_some_and(|&(_, b)| b < end_byte) {
            closed.pop();
        }
        closed.push((start_byte, end_byte));
    }
    closed.reverse();
    super::glue::join(pieces, |at| {
        let n = closed.partition_point(|(_, end)| *end < at);
        closed.get(n).is_some_and(|&(a, _)| a < at)
    });
    Ok(resolved)
}

#[test]
fn box_grammar_is_checked_before_layout() {
    assert!(Spec::parse("line 0.23 left").is_ok());
    for s in [
        "em NaN right",
        "bp -1 center",
        "line 1 left extra",
        "line 5 center",
        "em 1 bad",
    ] {
        assert!(Spec::parse(s).is_err());
    }
    let mut p = Paragraph::default();
    assert!(p.text_box("end", None).is_err());
    p.text_box("bp 20 center", None).unwrap();
    p.text_box("end", None).unwrap();
    assert_eq!(p.glues.len(), 2);
}
