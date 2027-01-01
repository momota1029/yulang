//! The absolute placements use integer PDF points. Keep the full physical
//! paper dimensions in TeX and round down only for integer placement bounds.
mod frames;
#[derive(Clone, Copy, Default, PartialEq)]
pub(super) enum Japanese {
    #[default]
    Auto,
    Ptex,
    Mincho,
    Medium,
}

impl Japanese {
    pub(super) fn opentype(self) -> bool {
        matches!(self, Self::Mincho | Self::Medium)
    }
}

#[derive(Clone, Copy, PartialEq)]
enum MathFace {
    StockSans,
    Sans,
    LuaSans,
    Serif,
    Termes,
    Professional,
    NewTx,
}

#[derive(Clone, Copy)]
pub(in super::super) struct Layout {
    pub(super) frames: frames::Style,
    pub(super) page_width: u16,
    pub(super) page_height: u16,
    pub(super) left: u16,
    right: u16,
    pub(super) top: u16,
    bottom: u16,
    stock: Option<(f64, f64)>,
    pub(super) line_band: u16,
    math: Option<MathFace>,
    // The original 720 x 405 style specifies both fonts directly in bp.
    beamer: Option<(u16, u16)>,
}
impl Layout {
    pub(in super::super) const SLIDES: Self = Self {
        frames: frames::Style::PLAIN,
        page_width: 720,
        page_height: 405,
        left: 32,
        right: 32,
        top: 32,
        bottom: 32,
        stock: None,
        line_band: 25,
        math: None,
        beamer: None,
    };

    pub(in super::super) fn read(text: &str) -> Result<Self, String> {
        let mut lines = text.lines();
        if lines.next() != Some("beamer-169") {
            return Err("unknown slide format".into());
        }
        let mut options = lines.next().unwrap_or("11 14 28 28").split_whitespace();
        let mut number = || {
            options
                .next()
                .and_then(|s| s.parse::<u16>().ok())
                .ok_or("invalid beamer-169 options")
        };
        let (body, title, left, right) = (number()?, number()?, number()?, number()?);
        // Older print jobs supply only the four integer design choices.
        // Retain fractional PDF points in the physical media box. Only
        // the available text area and placement checks use whole points.
        let (stock, bottom) = match options.next() {
            None => (None, 8),
            Some("stock") => {
                let mut dimension = || {
                    options
                        .next()
                        .and_then(|s| s.parse::<f64>().ok())
                        .filter(|x| (48.0..=14400.0).contains(x))
                        .ok_or("invalid Beamer stock size")
                };
                let size = (dimension()?, dimension()?);
                let foot = options
                    .next()
                    .and_then(|s| s.parse::<u16>().ok())
                    .ok_or("invalid Beamer bottom margin")?;
                (Some(size), foot)
            }
            _ => return Err("invalid beamer-169 options".into()),
        };
        if !(8..=20).contains(&body) {
            return Err("invalid Beamer body size".into());
        }
        let layout = Self {
            frames: frames::Style::PLAIN,
            page_width: stock.map_or(453, |s| s.0 as u16),
            page_height: stock.map_or(255, |s| s.1 as u16),
            stock,
            bottom,
            left,
            right,
            top: 8,
            line_band: if body == 11 { 14 } else { (body * 6 + 2) / 5 },
            math: None,
            beamer: Some((body, title)),
        };
        if lines.next().is_some()
            || options.next().is_some()
            || bottom >= layout.page_height - layout.top
            || title == 0
            || title > layout.page_height
            || left.saturating_add(right) >= layout.page_width
        {
            return Err("invalid beamer-169 options".into());
        }
        Ok(layout)
    }
    pub(super) fn width(self) -> u16 {
        self.page_width - self.left - self.right
    }
    pub(super) fn body_size(self) -> u16 {
        self.beamer.map_or(18, |b| b.0)
    }

    pub(super) fn sheet(self) -> (f32, f32) {
        match self.stock {
            Some((w, h)) => (w as f32, h as f32),
            None if self.beamer.is_some() => (453.5433, 255.1181),
            None => (self.page_width as f32, self.page_height as f32),
        }
    }

    pub(in super::super) fn select_math(&mut self, spans: &[super::Span]) {
        // The stock slide compositor uses Computer Modern for variables.
        // A mixed document may explicitly request a sans-serif math face.
        let mut choice = None;
        let mut fallback = None;
        for span in spans.iter().filter(|s| s.family == "layout") {
            let face = if span.name.starts_with("beamer-v1 ") {
                MathFace::Serif
            } else if let Some(name) = span
                .name
                .strip_prefix("slide-v1 ")
                .and_then(|s| s.split_ascii_whitespace().next())
            {
                let name = name.strip_prefix("ptex-").unwrap_or(name);
                match name.rsplit_once('-') {
                    Some(("medium-ja-latin" | "medium-ja-latin-bold", "sansmath")) => {
                        MathFace::LuaSans
                    }
                    Some((_, "sansmath")) => MathFace::Sans,
                    Some((_, "serifmath")) => MathFace::Serif,
                    Some((_, "termes")) => MathFace::Termes,
                    Some((_, "newtx")) => MathFace::NewTx,
                    // The stock theme uses the flowing compositor for
                    // tables. Its text is sans, its formulae are still CM.
                    _ if matches!(name, "sans" | "sans-bold" | "ja" | "ja-bold") => MathFace::Serif,
                    // Native IPA/Latin slides without a math override
                    // use the math font's own letters. Beamer otherwise
                    // replaces them by sans letters from the text face.
                    _ if matches!(name, "ipa" | "ja-latin" | "ja-latin-bold") => {
                        // Headers and footers can omit the suffix even
                        // when the body chose an explicit math family.
                        fallback = Some(MathFace::Professional);
                        continue;
                    }
                    _ => continue,
                }
            } else {
                continue;
            };
            if choice.is_some_and(|first| first != face) {
                return;
            }
            choice = Some(face);
        }
        self.math = choice.or(fallback);
    }

    pub(super) fn lua_sans(self) -> bool {
        self.math == Some(MathFace::LuaSans)
    }

    pub(super) fn stock_sans(self) -> bool {
        self.math == Some(MathFace::StockSans)
    }

    pub(super) fn stock_frames(self) -> bool {
        self.frames.only_flow && self.stock_sans()
    }

    pub(super) fn ptex_frames(self) -> bool {
        self.frames.only_flow
            && self.frames.japanese == Japanese::Ptex
            && matches!(
                self.math,
                None | Some(MathFace::StockSans | MathFace::Serif)
            )
    }

    pub(super) fn termes(self) -> bool {
        self.math == Some(MathFace::Termes)
    }

    pub(super) fn math_setup(self, xelatex: bool) -> &'static str {
        match self.math {
            Some(MathFace::Termes) if xelatex => {
                r"\IfFontExistsTF{texgyretermes-regular.otf}
  {\setmainfont[BoldFont=texgyretermes-bold.otf,ItalicFont=texgyretermes-italic.otf,
    BoldItalicFont=texgyretermes-bolditalic.otf]{texgyretermes-regular.otf}}{}
\usefonttheme[onlymath]{serif}"
            }
            Some(MathFace::Serif | MathFace::Termes) => r"\usefonttheme[onlymath]{serif}",
            Some(MathFace::Professional) => r"\usefonttheme{professionalfonts}",
            Some(MathFace::NewTx) => {
                r"\IfFileExists{newtxmath.sty}{\usefonttheme{professionalfonts}\usepackage{newtxmath}}{}"
            }
            // Match the native sans-serif variables while preserving the
            // math font for operators, accents, delimiters and scripts.
            Some(MathFace::Sans | MathFace::LuaSans) if xelatex => {
                r"\IfFileExists{unicode-math.sty}{%
  \usefonttheme{professionalfonts}
  \usepackage{unicode-math}
  \setmathfont{latinmodern-math.otf}
  \IfFontExistsTF{Liberation Sans Italic}
    {\setmathfont[range=it/{latin,Latin}->up]{Liberation Sans Italic}}{}
  \let\bm\symbf
  \let\boldsymbol\symbf
}{}"
            }
            _ => "",
        }
    }
    fn class_size(self, body: u16) -> u16 {
        body.clamp(if self.frames.only_flow { 8 } else { 10 }, 12)
    }

    pub(super) fn paper_setup(self, dvipdfmx: bool) -> String {
        let driver = if dvipdfmx { "dvipdfmx," } else { "" };
        let Some((body, _)) = self.beamer else {
            return format!(
                r"\documentclass[{driver}aspectratio=169]{{beamer}}
\geometry{{paperwidth=720bp,paperheight=405bp}}"
            );
        };
        let class_size = self.class_size(body);
        // Beamer already centres ordinary frames. The positioned
        // compositor needs a top origin for its drawing coordinates.
        let align = if self.stock_frames() { "" } else { ",t" };
        let (w, h) = self.stock.unwrap_or((453.543307, 255.11811));
        let matches = |mm: f64, bp: f64| (mm * 72. / 25.4 - bp).abs() < 0.0001;
        // A theme can read \insertaspectratio. Recover the class option
        // only for the actual Beamer stock, including its absolute size.
        let stock = [
            (43, 128., 96.),
            (32, 135., 90.),
            (54, 125., 100.),
            (141, 148.5, 105.),
            (149, 140., 90.),
            (169, 160., 90.),
            (1610, 160., 100.),
            (2013, 140., 91.),
        ]
        .into_iter()
        .find(|&(_, x, y)| matches(x, w) && matches(y, h));
        if self.stock_sans()
            && let Some((ratio, _, _)) = stock
        {
            return format!(
                r"\documentclass[{driver}aspectratio={ratio},{class_size}pt{align}]{{beamer}}"
            );
        }
        let sheet = if matches(160., w) && matches(90., h) {
            String::from("paperwidth=160mm,paperheight=90mm")
        } else {
            format!("paperwidth={w:.6}bp,paperheight={h:.6}bp")
        };
        format!(
            r"\documentclass[{driver}aspectratio=169,{class_size}pt{align}]{{beamer}}
\geometry{{{sheet}}}"
        )
    }

    pub(super) fn setup(self) -> String {
        let paper = self.paper_setup(false);
        let style = if let Some((body, title)) = self.beamer {
            let size = if title == 14 {
                "14.4pt".to_string()
            } else {
                format!("{title}pt")
            };
            let leading = (title as f32 * 1.25).round();
            let text = if body == self.class_size(body) {
                String::from(r"\normalsize")
            } else {
                let pitch = if body < 10 {
                    f64::from(body + 2)
                } else {
                    1.2 * f64::from(body)
                };
                format!(r"\fontsize{{{body}pt}}{{{pitch:.1}pt}}\selectfont")
            };
            format!(
                r"\def\yuTextSize{{{text}}}
\def\yuTitleSize{{\fontsize{{{size}}}{{{leading}pt}}\selectfont\usebeamercolor[fg]{{frametitle}}}}
\def\yuTitleGap{{6bp}}"
            )
        } else {
            r"\def\yuTextSize{\fontsize{18bp}{25bp}\selectfont}
\def\yuTitleSize{\fontsize{26bp}{32bp}\selectfont\bfseries\color{yuTitle}}
\def\yuTitleGap{10bp}"
                .to_string()
        };
        format!(
            r"{paper}
{style}
\def\yuBodyWidth{{{}bp}}
\def\yuInset{{{}bp}}
\def\yuBodyHeight{{{}bp}}",
            self.width(),
            self.top,
            self.page_height - self.top - self.bottom,
        )
    }
}
