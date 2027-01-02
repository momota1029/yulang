use super::{Book, Error};
use std::collections::BTreeMap;

pub struct PageStyle {
    pub(in super::super) guides: Option<String>,
    pub(in super::super) width: f32,
    pub(in super::super) scanned_width: Option<f64>,
    pub(in super::super) height: f32,
    pub(in super::super) even: f32,
    pub(super) sans_label: bool,
    pub(super) modern: bool,
    pub(super) lua: bool,
    pub(super) xurl: bool,
    pub(super) fixed_design: bool,
    pub(super) table_skip: f32,
    pub(super) english: bool,
    pub(super) columns: bool,
    pub(super) gutter: f32,
    pub(super) column_rule: f32,
    pub(super) jot: f32,
    pub(super) xe: u8,
    pub(super) article_font: Option<bool>,
    pub(super) ptex_article: bool,
    pub(super) roman_symbols: Option<usize>,
    pub(super) bx_xe: bool,
    pub(super) ipa: bool,
    pub(super) unit: f32,
    pub(super) left: f32,
    pub(super) top: f32,
    pub(super) em: f32,
    pub(super) zw: f32,
    pub(super) cv: f32,
    pub(super) leading: f32,
    pub(super) top_skip: f32,
    pub(super) indent: f32,
    pub(super) parskip: f32,
    pub(super) class_parskip: bool,
    pub(super) emergency_stretch: Option<f32>,
    pub(super) rule_only: f32,
    pub(super) title: f32,
    pub(super) rule_before: f32,
    pub(super) rule_after: f32,
    pub(super) sub_before: f32,
    pub(super) sub_after: f32,
    pub(super) above: f32,
    pub(super) below: f32,
    pub(super) display_flex: Option<(f32, f32)>,
    pub(super) above_short: f32,
    pub(super) below_short: f32,
    pub(super) cover: bool,
    pub(super) custom: bool,
    pub(super) book: bool,
    pub(super) twoside: bool,
    pub(super) part_page: bool,
    pub(super) open: u8,
    pub(super) headsep: f32,
    pub(super) head_width: Option<f32>,
    pub(super) head_rule: f32,
    pub(super) left_normal: bool,
    pub(super) right_normal: bool,
    pub(super) footskip: f32,
    pub(super) names: Vec<String>,
    pub(super) links: Vec<Option<usize>>,
    pub(super) roman: bool,
    pub(super) extra: bool,
    pub(super) left_head: String,
    pub(super) right_head: String,
    pub(super) left_foot: String,
    pub(super) ink: [u8; 3],
    pub(super) muted: [u8; 3],
    pub(super) link: [u8; 3],
    pub(super) explicit_link: bool,
    pub(super) mint: [u8; 3],
}

pub(super) fn decode(s: &str) -> Result<String, &'static str> {
    if s.len() > 2048 || s.chars().any(char::is_control) {
        return Err("invalid layout text");
    }
    Ok(s.replace('\u{a0}', " "))
}

impl PageStyle {
    /// The standard pTeX article keeps its Computer Modern optical designs.
    pub fn ptex_computer_modern(&self) -> bool {
        self.ptex_article && self.article_font == Some(false)
    }

    /// Magnification of the Computer Modern math designs, if selected.
    /// jsclasses can enlarge an entire 10pt page, including 7pt and
    /// 5pt scripts. With nomag the printed size selects the design.
    pub fn cm_math_magnification(&self) -> Option<f32> {
        if let Some(lmodern) = self.article_font {
            return (!lmodern).then_some(1.);
        }
        if self.modern || self.lua || self.xe != 0 || self.bx_xe {
            return None;
        }
        Some(if self.fixed_design {
            self.em / (10. * super::PT)
        } else {
            1.
        })
    }

    pub(super) fn read(s: &str) -> Result<Self, &'static str> {
        let (s, guides) = match s.split_once(" guides=") {
            Some((fields, guides)) if guides.len() <= 786432 => (fields, Some(guides.to_owned())),
            Some(_) => return Err("too many layout coordinates"),
            None => (s, None),
        };
        if s.len() > 8192 {
            return Err("too many layout settings");
        }
        let mut values = BTreeMap::new();
        for field in s.split_ascii_whitespace() {
            let (key, v) = field.split_once('=').ok_or("expected layout field")?;
            if values.insert(key, v).is_some() {
                return Err("repeated layout field");
            }
        }
        let dim = |k: &str, min: f32, max: f32| {
            values
                .get(k)
                .and_then(|v| v.parse::<f32>().ok())
                .filter(|v| (min..=max).contains(v))
                .ok_or("invalid dimension in layout")
        };
        let gap = |k| dim(k, 0., 288.);
        let flag = |k| {
            values
                .get(k)
                .and_then(|v| v.parse::<bool>().ok())
                .ok_or("invalid layout flag")
        };
        let label = |k| {
            values
                .get(k)
                .map_or_else(|| Ok(String::new()), |v| decode(v))
        };
        let color = |k, default| -> Result<[u8; 3], &'static str> {
            let Some(v) = values.get(k) else {
                return Ok(default);
            };
            let n = u32::from_str_radix(v, 16)
                .ok()
                .filter(|_| v.len() == 6)
                .ok_or("invalid layout color")?;
            Ok([(n >> 16) as u8, (n >> 8) as u8, n as u8])
        };
        let class_parskip = values.contains_key("article_font") && !values.contains_key("parskip");
        let width = dim("width", 100., 14400.)?;
        let scanned_width = values
            .get("margins_mm")
            .and_then(|v| super::ptex::measure(v))
            .filter(|&v| (v - f64::from(width)).abs() < 0.001);
        Ok(Self {
            guides,
            scanned_width,
            english: values.get("english") == Some(&"true"),
            columns: values.get("columns") == Some(&"2"),
            gutter: if values.contains_key("gutter") {
                gap("gutter")?
            } else {
                0.
            },
            jot: if values.contains_key("jot") {
                gap("jot")?
            } else {
                0.3 * dim("em", 3., 96.)?
            },
            column_rule: if values.contains_key("columnrule") {
                gap("columnrule")?
            } else {
                0.
            },
            xe: match values.get("xe").copied() {
                None => 0,
                Some("10") => 10,
                Some("11") => 11,
                Some("12") => 12,
                _ => return Err("invalid article design size"),
            },
            article_font: match values.get("article_font").copied() {
                None => None,
                Some("cm") => Some(false),
                Some("lmodern") => Some(true),
                _ => return Err("invalid article font"),
            },
            roman_symbols: None,
            ptex_article: match values.get("article_japanese").copied() {
                None => false,
                Some("ptex") if values.contains_key("article_font") => true,
                _ => return Err("invalid article Japanese mode"),
            },
            ipa: values.get("ipaex") == Some(&"true"),
            bx_xe: values.get("bx_xe") == Some(&"true"),
            modern: values.get("modern") == Some(&"true"),
            lua: values.get("engine") == Some(&"lua"),
            xurl: values.get("xurl") == Some(&"true"),
            fixed_design: values.get("optical") == Some(&"1000")
                || values.get("design_scale") == Some(&"1000"),
            // \bigskipamount is 12pt in the input coordinates even
            // under nomag*, where a body em grows with the font size.
            table_skip: if values.contains_key("xe") {
                12. * super::PT
            } else if values.contains_key("design_scale") {
                1200. * dim("em", 3., 96.)? / dim("design_scale", 100., 12000.)?
            } else {
                1.2 * dim("em", 3., 96.)?
            },
            sans_label: values.get("tag") == Some(&"sans"),
            unit: if values.contains_key("unit") {
                dim("unit", 3., 96.)?
            } else {
                dim("zw", 3., 96.)?.round()
            },
            width,
            height: dim("height", 120., 14400.)?,
            left: dim("left", 0., 14400.)?,
            top: dim("top", 0., 14400.)?,
            even: dim("even", 0., 14400.)?,
            em: dim("em", 3., 96.)?,
            zw: dim("zw", 3., 96.)?,
            cv: dim("cv", 3., 180.)?,
            leading: dim("leading", 3., 288.)?,
            top_skip: gap("top_skip")?,
            indent: gap("indent")?,
            parskip: if class_parskip { 0. } else { gap("parskip")? },
            class_parskip,
            emergency_stretch: values
                .contains_key("emergency")
                .then(|| dim("emergency", 0., 14400.))
                .transpose()?,
            title: dim("title", 3., 180.)?,
            rule_only: gap("rule_only")?,
            rule_before: gap("rule_before")?,
            rule_after: gap("rule_after")?,
            sub_before: gap("sub_before")?,
            sub_after: gap("sub_after")?,
            above: gap("above")?,
            below: gap("below")?,
            display_flex: if values.contains_key("display_plus")
                || values.contains_key("display_minus")
            {
                Some((gap("display_plus")?, gap("display_minus")?))
            } else {
                None
            },
            above_short: gap("above_short")?,
            below_short: gap("below_short")?,
            cover: flag("cover")?,
            custom: flag("custom")?,
            book: values.get("class") == Some(&"book"),
            // Older sheets only supplied the horizontal offsets.
            twoside: if values.contains_key("twoside") {
                flag("twoside")?
            } else {
                dim("left", 0., 14400.)? != dim("even", 0., 14400.)?
            },
            part_page: matches!(values.get("class"), Some(&"book" | &"report")),
            open: values
                .get("open")
                .and_then(|v| v.parse::<u8>().ok())
                .filter(|&n| n <= 2)
                .ok_or("invalid chapter opening")?,
            names: values.get("links").map_or_else(Vec::new, |links| {
                links.split(',').take(64).map(str::to_owned).collect()
            }),
            links: Vec::new(),
            roman: false,
            extra: false,
            headsep: dim("headsep", -32., 200.)?,
            head_width: values
                .contains_key("head_width")
                .then(|| dim("head_width", 1., 14400.))
                .transpose()?,
            head_rule: if values.contains_key("head_rule") {
                dim("head_rule", 0., 64.)?
            } else {
                0.
            },
            footskip: gap("footskip")?,
            left_head: label("left_head")?,
            right_head: label("right_head")?,
            left_normal: values.get("left_normal") == Some(&"true"),
            right_normal: values.get("right_normal") == Some(&"true"),
            left_foot: label("left_foot")?,
            ink: color("ink", [0; 3])?,
            muted: color("muted", [0; 3])?,
            link: color("blueink", [0; 3])?,
            explicit_link: values.contains_key("blueink"),
            mint: color("mint", [225, 242, 237])?,
        })
    }
    pub(in super::super) fn validate(&self, book: &Book) -> Result<(), Error> {
        if self.columns
            && (self.width - self.gutter < 6. * self.zw || self.column_rule > self.gutter)
        {
            return Err(Error::Geometry);
        }
        if book.frame.is_none()
            || self.top + self.height > book.settings.height + 0.002
            || self.left.max(self.even) + self.width > book.settings.width + 0.002
            || self.leading < self.zw
            || self.indent >= self.width
            || self.zw > self.height
        {
            return Err(Error::Geometry);
        }
        Ok(())
    }
}
