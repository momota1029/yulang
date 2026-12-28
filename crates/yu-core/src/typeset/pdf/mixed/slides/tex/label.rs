use super::super::super::{Alignment, Content, Error, Paragraph, Shaper, label::shape};

// Labels in a TeX picture have no automatic Japanese/Latin glue. Measure
// the shaped runs as one box, including ligatures. The vertical reference
// uses the unscaled box, as in a raisebox surrounding a conditional resize.
pub(in super::super::super) fn fit_labels(
    ps: &[Paragraph],
    shapers: &mut [Shaper<'_, '_>],
) -> Result<Option<Vec<Paragraph>>, Error> {
    let mut result: Option<Vec<Paragraph>> = None;
    for (i, p) in ps.iter().enumerate() {
        let Some(mut style) = p.slide_format else {
            continue;
        };
        let Some(measure) = style.label else { continue };
        let mut width = 0.;
        let (mut up, mut down) = (0, 0);
        for (k, run) in p.runs.iter().enumerate() {
            let size = run.size.ok_or(Error::Geometry)?;
            match run.content {
                Content::Text => {
                    let end = p.runs.get(k + 1).map_or(p.text.len(), |r| r.start);
                    let text = &p.text[run.start..end];
                    let shaper = shapers.get_mut(run.face).ok_or(Error::Font)?;
                    let (glyphs, advance) = shape(&p.text, run.start..end, shaper, size, None)?;
                    width += advance * f64::from(size) * 1000.;
                    if text
                        .chars()
                        .any(|c| matches!(c,'\u{3000}'..='\u{9fff}'|'\u{ff00}'..='\u{ffef}'))
                    {
                        up = up.max((880. * size).round() as u64);
                        down = down.max((120. * size).round() as u64);
                    } else {
                        for g in glyphs {
                            let (a, b) = shaper.ink(&g, size);
                            up = up.max(a);
                            down = down.max(b);
                        }
                    }
                }
                Content::Object(obj) => {
                    width += f64::from(obj.width) * f64::from(size);
                    up = up.max((obj.up as f32 * size).round() as u64);
                    down = down.max((obj.down as f32 * size).round() as u64);
                }
                _ => {
                    return Err(Error::Furniture(
                        "text_box requires inline text or math".into(),
                    ));
                }
            }
        }
        let limit = f64::from(measure);
        let slack = (limit - width).max(0.);
        style.dx += match p.block.align {
            Alignment::Center => (slack / 2.).round() as i32,
            Alignment::Right => slack.round() as i32,
            _ => 0,
        };
        style.baseline = style
            .baseline
            .saturating_add_signed(((up as i64 - down as i64) / 2) as i32);
        let fitted = &mut result.get_or_insert_with(|| ps.to_vec())[i];
        fitted.block.align = Alignment::Left;
        if width > limit {
            let factor = (limit / width) as f32;
            for run in &mut fitted.runs {
                if let Some(size) = &mut run.size {
                    *size *= factor
                }
            }
        }
        fitted.slide_format = Some(style);
    }
    Ok(result)
}
