//! The outer template determines Beamer's text height and its title strut.
//! Do not silently replace the class margins by integer panel coordinates.
use super::super::Span;
use super::{Japanese, Layout, MathFace};
use std::fmt::Write;

#[derive(Clone, Copy, Default)]
enum Suffix {
    #[default]
    Roman,
    Second,
    None,
}

#[derive(Clone, Copy, Default)]
pub(in super::super) struct Style {
    pub(in super::super) flowing: bool,
    pub(in super::super) only_flow: bool,
    pub(in super::super) plain_tables: bool,
    pub(in super::super) numbered: bool,
    pub(in super::super) japanese: Japanese,
    appendix: bool,
    boadilla: bool,
    seagull: bool,
    dot: bool,
    jot: Option<u32>,
    margins: Option<(f64, f64)>,
    color: Option<[u8; 3]>,
    bold: bool,
    suffix: Suffix,
}

impl Style {
    pub(super) const PLAIN: Self = Self {
        flowing: false,
        only_flow: false,
        plain_tables: false,
        numbered: false,
        appendix: false,
        boadilla: false,
        seagull: false,
        dot: false,
        jot: None,
        japanese: Japanese::Auto,
        margins: None,
        color: None,
        bold: false,
        suffix: Suffix::Roman,
    };
}

impl Layout {
    pub(in super::super::super) fn frame_style(&mut self, spans: &[Span]) -> Result<(), String> {
        let starts = spans.iter().filter(|s| s.kind == "slide-start");
        let count = spans
            .iter()
            .filter(|s| matches!(s.kind, "slide-flow" | "slide-source"))
            .count();
        let mut style = Style {
            flowing: count > 0,
            only_flow: count > 0 && starts.clone().count() == count,
            ..Style::default()
        };
        // Preserve native tabular rule overlap if no table needs the
        // array package. The package changes widths for the whole deck.
        style.plain_tables = style.only_flow
            && spans
                .iter()
                .filter_map(|s| s.name.strip_prefix("tabular "))
                .all(|spec| spec.contains(" overlap ") && !spec.contains([':', 'X']));
        for span in starts {
            if span.family != "screen" {
                continue;
            }
            let label = span.text.strip_suffix("-plain").unwrap_or(&span.text);
            style.numbered |= matches!(label, "frame" | "restart" | "appendix");
            style.appendix |= label == "restart";
            if style.margins.is_some() {
                continue;
            }
            // With standard Beamer fonts the class already replaces
            // letters, numbers and operators. Keep that setup intact.
            let spec = if let Some(rest) = span.name.strip_suffix(" sansmath") {
                self.math = Some(MathFace::StockSans);
                rest
            } else {
                span.name
            };
            let mut fields = spec.split_whitespace();
            let mut dimension = || {
                fields
                    .next()
                    .and_then(|s| s.parse::<f64>().ok())
                    .filter(|x| x.is_finite() && *x >= 0.)
                    .ok_or("invalid slide margin")
            };
            let left = dimension()?;
            let right = dimension()?;
            if left + right >= f64::from(self.sheet().0) {
                return Err("invalid slide margins".into());
            }
            style.margins = Some((left, right));
            style.jot = Some(
                u32::try_from(span.level)
                    .ok()
                    .filter(|n| *n <= 72000)
                    .ok_or("invalid equation row spacing")?,
            );
            let mut color = || {
                fields
                    .next()
                    .and_then(|s| s.parse::<u8>().ok())
                    .ok_or("invalid title color")
            };
            style.color = Some([color()?, color()?, color()?]);
            style.bold = match fields.next() {
                Some("bold") => true,
                Some("normal") => false,
                _ => return Err("invalid title series".into()),
            };
            style.suffix = match fields.next() {
                Some("roman") => Suffix::Roman,
                Some("second") => Suffix::Second,
                Some("none") => Suffix::None,
                _ => return Err("invalid continuation template".into()),
            };
            let mut option = |name: &str| match fields.next() {
                Some("default") | None => Ok(false),
                Some(s) if s == name => Ok(true),
                _ => Err("invalid frame template"),
            };
            style.boadilla = option("Boadilla")?;
            style.seagull = option("seagull")?;
            style.dot = option("dot")?;
            style.japanese = match fields.next() {
                Some("ptex") => Japanese::Ptex,
                Some("mincho") => Japanese::Mincho,
                Some("medium") => Japanese::Medium,
                Some("default") | None => Japanese::Auto,
                _ => return Err("invalid Beamer Japanese family".into()),
            };
            if fields.next().is_some() {
                return Err("invalid frame settings".into());
            }
        }
        if style.flowing && self.math.is_none() {
            self.math = Some(MathFace::Serif);
        }
        self.frames = style;
        Ok(())
    }

    pub(in super::super) fn frame_setup(self) -> String {
        let style = self.frames;
        let mut out = String::new();
        if style.boadilla {
            out.push_str("\n\\usetheme{Boadilla}");
        }
        if style.seagull {
            out.push_str("\n\\usecolortheme{seagull}");
        }
        if style.dot {
            out.push_str("\n\\setbeamertemplate{itemize item}{$\\bullet$}");
        }
        if style.appendix {
            out.push_str("\n\\usepackage{appendixnumberbeamer}");
        }
        if style.numbered {
            out.push_str("\n\\setbeamertemplate{footline}[frame number]");
        }
        if let Some(n) = style.jot.filter(|&n| n != 3000) {
            write!(out, "\n\\setlength{{\\jot}}{{{}pt}}", f64::from(n) / 1000.).unwrap();
        }
        if !style.flowing {
            return out;
        }
        let (left, right) = style
            .margins
            .unwrap_or((f64::from(self.left), f64::from(self.right)));
        let optical = !style.japanese.opentype();
        let em = match self.body_size() {
            8 if optical => 8.50012,
            9 if optical => 9.24994,
            11 => 10.95,
            12 if optical => 11.74988,
            other => f64::from(other),
        } * 72.
            / 72.27;
        let default_margin = if style.boadilla {
            Some(em)
        } else if self.stock_frames() {
            Some(10. * 72. / 25.4)
        } else {
            None
        };
        if default_margin.is_none_or(|d| (left - d).abs() > 1e-4 || (right - d).abs() > 1e-4) {
            write!(
                out,
                "\n\\setbeamersize{{text margin left={},text margin right={}}}",
                length(left),
                length(right)
            )
            .unwrap();
        }
        // The screen metadata stores rounded RGB bytes. Let Beamer keep
        // its exact 0.7 blue (or seagull black) when the theme supplies it.
        // Re-emitting 179/255 also invents a title style on the next import.
        let theme_color = if style.seagull { [0; 3] } else { [51, 51, 179] };
        if let Some([r, g, b]) = style.color
            && !((self.stock_frames() || style.boadilla) && [r, g, b] == theme_color)
        {
            write!(out,"\n\\definecolor{{frameTitle}}{{RGB}}{{{r},{g},{b}}}\n\\setbeamercolor{{frametitle}}{{fg=frameTitle}}\n\\setbeamercolor{{title}}{{fg=frameTitle}}").unwrap();
        }
        if style.bold {
            out.push_str("\n\\setbeamerfont{frametitle}{series=\\bfseries}");
        }
        match style.suffix {
            Suffix::Roman => (),
            Suffix::Second => {
                out.push_str("\n\\setbeamertemplate{frametitle continuation}[from second]")
            }
            Suffix::None => out.push_str("\n\\setbeamertemplate{frametitle continuation}{}"),
        }
        out
    }
}

fn length(bp: f64) -> String {
    let mm = bp * 25.4 / 72.;
    for precision in 0..=3 {
        let scale = 10f64.powi(precision);
        let n = (mm * scale).round() / scale;
        if (n - mm).abs() < 0.00001 {
            return format!("{n}mm");
        }
    }
    format!("{}bp", (bp * 1000.).round() / 1000.)
}
