//! A frame contains only drawing values. Repainting a resized window never
//! resumes the script, consumes input, or changes the simulation clock.
mod records;
use super::raster::{Images, Sprite};

use gpui::{
    App, Bounds, FillOptions, PathBuilder, PathStyle, Pixels, TextAlign, TextRun, Window, point,
    px, rgb,
};
use records::{Item, Segment};

pub(super) struct Picture {
    width: f32,
    height: f32,
    items: Vec<Item>,
}

impl Picture {
    pub(super) fn extent(&self) -> gpui::Size<Pixels> {
        gpui::size(px(self.width), px(self.height))
    }

    pub(super) fn parse(
        width: f32,
        height: f32,
        contents: &str,
        images: &Images,
    ) -> Result<Self, String> {
        if [width, height].iter().any(|&n| !n.is_finite() || n <= 0.) {
            return Err("expected positive finite drawing dimensions".into());
        }
        // A short record can draw a complex sprite many times. Bound the
        // expanded frame before replacing the previous picture.
        let (mut runs, mut layers) = (0, 0);
        let items = contents
            .split('\t')
            .enumerate()
            .map(|(i, record)| {
                let item = records::parse(record, images)
                    .map_err(|why| format!("drawing record {}: {why}", i + 1))?;
                if let Item::Sprite { image, .. } = &item {
                    let (n, m) = image.cost();
                    runs += n;
                    layers += m;
                    if runs > 131072 || layers > 8192 {
                        return Err("too many sprite runs or colors in one frame".to_string());
                    }
                }
                Ok(item)
            })
            .collect::<Result<_, _>>()?;
        Ok(Self {
            width,
            height,
            items,
        })
    }

    pub(super) fn paint(&self, bounds: Bounds<Pixels>, window: &mut Window, cx: &mut App) {
        let scale = (f32::from(bounds.size.width) / self.width)
            .min(f32::from(bounds.size.height) / self.height);
        if !scale.is_finite() || scale <= 0. {
            return;
        }
        let at = |[x, y]: [f32; 2]| bounds.origin + point(px(x * scale), px(y * scale));
        let mut opacity = 1.0;
        for item in &self.items {
            match item {
                Item::Opacity(value) => opacity = *value,
                Item::Sprite { image, transform } => image.paint(*transform, at, opacity, window),
                Item::Path {
                    width,
                    ink,
                    fill,
                    dash,
                    segments,
                } => {
                    let mut draw = |mut builder: PathBuilder, color| {
                        for &segment in segments {
                            match segment {
                                Segment::Move(p) => builder.move_to(at(p)),
                                Segment::Line(p) => builder.line_to(at(p)),
                                Segment::Cubic(a, b, p) => {
                                    builder.cubic_bezier_to(at(p), at(a), at(b))
                                }
                                Segment::Close => builder.close(),
                            }
                        }
                        if let Ok(path) = builder.build() {
                            window.paint_path(path, rgb(color).opacity(opacity));
                        }
                    };
                    if let Some(color) = fill {
                        let style = PathStyle::Fill(FillOptions::non_zero());
                        draw(PathBuilder::fill().with_style(style), *color);
                    }
                    if *width > 0. {
                        let mut pen = PathBuilder::stroke(px(width * scale));
                        if let Some([a, b]) = dash {
                            pen = pen.dash_array(&[px(a * scale), px(b * scale)]);
                        }
                        draw(pen, *ink);
                    }
                }
                Item::Text {
                    anchor,
                    size,
                    ink,
                    align,
                    text,
                } => {
                    let em = px(size * scale);
                    let run = TextRun {
                        len: text.len(),
                        font: window.text_style().font(),
                        color: rgb(*ink).opacity(opacity).into(),
                        ..Default::default()
                    };
                    let line =
                        window
                            .text_system()
                            .shape_line(text.clone().into(), em, &[run], None);
                    let origin = at(*anchor) - point(line.width() * *align, em * 0.5);
                    let _ = line.paint(origin, em, TextAlign::Left, None, window, cx);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests;
