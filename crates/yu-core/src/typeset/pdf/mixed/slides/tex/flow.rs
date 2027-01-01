//! Layout of an editable frame between user-defined head and foot boxes.
//! Resolve vertical stretch after wrapping. The unit here is 1/1000 bp.
use super::{Paragraph, Row};
mod pagination;
mod tabular;
#[derive(Clone, Copy, PartialEq)]
pub(super) struct Setting {
    pub(super) top: u32,
    pub(super) bottom: u32,
    foot_rule: Option<u32>,
    measure: Option<u32>,
    fill: u16,
    total: u16,
    before: i32,
    before_shrink: u32,
    align: char,
    pub(super) side: char,
    pub(super) bibliography: Option<u16>,
    class: u32,
    pub(super) cm_sans: bool,
    pub(super) optical_quad: bool,
    pub(super) heros: bool,
    column: Option<Column>,
    new_paragraph: bool,
    cover_box: bool,
    pub(super) marker: super::marker::Kind,
    pub(super) short_display: bool,
    spacing: Spacing,
    pub(super) color_box: Option<ColorBox>,
    box_tail: u64,
}
#[derive(Clone, Copy, PartialEq)]
pub(super) struct ColorBox {
    pub(super) square: bool,
    normal_title: bool,
    pub(super) upper: [u8; 3],
    pub(super) lower: [u8; 3],
    pub(super) unlabelled: bool,
    left: u32,
    width: u32,
}
#[derive(Clone, Copy, Default, PartialEq)]
struct Spacing {
    parskip: i32,
    depth: u8,
    before: i32,
    between: i32,
    after: i32,
    shrink: [u32; 3],
    itemsep: Option<(u16, bool)>,
    ambient: i32,
}

impl Spacing {
    fn read<'a>(args: &mut impl Iterator<Item = &'a str>) -> Result<Self, String> {
        let mut number = || {
            args.next()
                .and_then(|s| s.parse::<i32>().ok())
                .ok_or("invalid paragraph spacing")
        };
        let parskip = number()?;
        let depth = number()?;
        let before = number()?;
        let between = number()?;
        let after = number()?;
        if !(0..=24).contains(&depth)
            || [parskip, after].iter().any(|n| n.unsigned_abs() > 64000)
            || [before, between].iter().any(|n| n.unsigned_abs() > 128000)
        {
            return Err("invalid list spacing".into());
        }
        let mut shrink = [0; 3];
        for (value, space) in shrink.iter_mut().zip([before, between, after]) {
            let n = number()?;
            if !(0..=128000).contains(&n) {
                return Err("invalid list glue".into());
            }
            *value = n.min(space.max(0)) as u32;
        }
        let field = args.next();
        let (itemsep, ambient) = if matches!(field, Some("itemsep" | "itemsep-mm")) {
            let n = args
                .next()
                .and_then(|s| s.parse::<u16>().ok())
                .filter(|&v| v <= 12000)
                .ok_or("invalid item separation")?;
            (Some((n, field == Some("itemsep-mm"))), args.next())
        } else {
            (None, field)
        };
        let ambient = ambient
            .and_then(|s| s.parse::<i32>().ok())
            .ok_or("invalid slide font size")?;
        if !(4..=48).contains(&ambient) {
            return Err("invalid slide font size".into());
        }
        Ok(Self {
            parskip,
            depth: depth as u8,
            before,
            between,
            after,
            shrink,
            itemsep,
            ambient,
        })
    }
}

#[derive(Clone, Copy, PartialEq)]
struct Column {
    group: u32,
    before: i32,
    align: char,
    em: u8,
    x: u32,
    width: u32,
}
impl Setting {
    pub(super) fn read<'a>(
        args: &mut impl Iterator<Item = &'a str>,
        class: i32,
        sheet: (f32, f32),
    ) -> Result<Self, String> {
        if ![sheet.0, sheet.1]
            .iter()
            .all(|v| (1.0..=2000.0).contains(v))
        {
            return Err("invalid Beamer sheet".into());
        }
        // Column starts and widths round independently to millipoints.
        let edge = (sheet.0 * 1000.).round() as u32 + 20;
        let mut args = args.peekable();
        let measure = if args.peek() == Some(&"width") {
            args.next();
            Some(
                args.next()
                    .and_then(|s| s.parse::<u32>().ok())
                    .filter(|&w| (1..=edge).contains(&w))
                    .ok_or("invalid slide measure")?,
            )
        } else {
            None
        };
        let has_rule = args.peek() == Some(&"rule");
        if has_rule {
            args.next();
        }
        let mut number = || {
            args.next()
                .and_then(|s| s.parse::<u32>().ok())
                .filter(|&n| n <= 2_000_000)
                .ok_or("invalid slide body extent")
        };
        let foot_rule = has_rule.then(&mut number).transpose()?;
        let top = number()?;
        let bottom = number()?;
        let align = args
            .next()
            .filter(|k| matches!(*k, "t" | "b" | "s" | "c"))
            .and_then(|s| s.chars().next())
            .ok_or("invalid vertical alignment")?;
        let mut count = || {
            args.next()
                .and_then(|s| s.parse::<u16>().ok())
                .ok_or("invalid slide stretch count")
        };
        let fill = count()?;
        let total = count()?;
        if fill > total {
            return Err("invalid slide stretch position".into());
        }
        let before = args
            .next()
            .and_then(|s| s.parse::<i32>().ok())
            .filter(|&n| (-64000..=em(sheet.1) as i32).contains(&n))
            .ok_or("invalid slide gap")?;
        let side = args
            .next()
            .filter(|k| {
                matches!(
                    *k,
                    "l" | "c"
                        | "r"
                        | "m"
                        | "e"
                        | "h"
                        | "p"
                        | "H"
                        | "P"
                        | "T"
                        | "N"
                        | "B"
                        | "w"
                        | "y"
                        | "v"
                        | "d"
                )
            })
            .and_then(|s| s.chars().next())
            .ok_or("invalid horizontal alignment")?;
        let bibliography = if matches!(side, 'w' | 'y') {
            Some(
                args.next()
                    .and_then(|v| v.parse::<u16>().ok())
                    .filter(|&n| n <= 12000)
                    .ok_or("invalid bibliography item separation")?,
            )
        } else {
            None
        };
        let color_box = if side.is_ascii_uppercase() {
            let mut color = || {
                args.next()
                    .and_then(|s| s.parse::<u8>().ok())
                    .ok_or("invalid block color")
            };
            let upper = [color()?, color()?, color()?];
            let lower = [color()?, color()?, color()?];
            let mut dim = || {
                args.next()
                    .and_then(|s| s.parse::<u32>().ok())
                    .filter(|&n| n <= edge)
                    .ok_or("invalid block measure")
            };
            let left = dim()?;
            let width = dim()?;
            if left + width > edge || width < 10000 {
                return Err("block outside Beamer sheet".into());
            }
            Some(ColorBox {
                square: matches!(side, 'T' | 'N' | 'B'),
                normal_title: side == 'N',
                upper,
                lower,
                unlabelled: false,
                left,
                width,
            })
        } else {
            None
        };
        let side = match side {
            'T' | 'N' => 'h',
            'B' => 'p',
            other => other.to_ascii_lowercase(),
        };
        if !matches!(class, 8000 | 9000 | 10000 | 11000 | 12000) || top + 10000 >= bottom {
            return Err("invalid slide text area".into());
        }
        // Older slide-v1 tags go directly from alignment to a column.
        let mut spacing = Spacing::default();
        let mut key = args.next();
        let cover_box = key == Some("cover");
        if cover_box {
            key = args.next();
        }
        if key == Some("s") {
            spacing = Spacing::read(&mut args)?;
            key = args.next();
        }
        let new_paragraph = key == Some("new-par");
        if new_paragraph {
            key = args.next();
        }
        let marker = super::marker::Kind::read(key);
        if marker != super::marker::Kind::Default {
            key = args.next();
        }
        let before_shrink = if key == Some("minus") {
            let shrink = args
                .next()
                .and_then(|s| s.parse::<u32>().ok())
                .filter(|&n| n <= 64000)
                .ok_or("invalid slide skip shrink")?;
            key = args.next();
            shrink
        } else {
            0
        };
        let column = if let Some(key) = key {
            let (key, before) = if key == "column-skip" {
                let skip = args
                    .next()
                    .and_then(|n| n.parse::<i32>().ok())
                    .filter(|n| n.unsigned_abs() <= 64000)
                    .ok_or("invalid gap before columns")?;
                (args.next().ok_or("missing column set")?, skip)
            } else {
                (key, 0)
            };
            let group = key
                .parse::<u32>()
                .ok()
                .filter(|&n| n > 0)
                .ok_or("invalid column set")?;
            let align = args
                .next()
                .filter(|key| matches!(*key, "t" | "T" | "c" | "b"))
                .and_then(|s| s.chars().next())
                .ok_or("invalid column alignment")?;
            let em = args
                .next()
                .and_then(|s| s.parse::<u8>().ok())
                .filter(|n| (4..=48).contains(n))
                .ok_or("invalid column font size")?;
            let mut dim = || {
                args.next()
                    .and_then(|s| s.parse::<u32>().ok())
                    .filter(|&v| v <= edge)
                    .ok_or("invalid column measure")
            };
            let x = dim()?;
            let width = dim()?;
            if width < 10000 || x + width > edge {
                return Err("column outside Beamer sheet".into());
            }
            Some(Column {
                group,
                before,
                align,
                em,
                x,
                width,
            })
        } else {
            None
        };
        Ok(Self {
            top,
            bottom,
            foot_rule,
            measure,
            fill,
            total,
            align,
            before,
            before_shrink,
            side,
            class: class as u32,
            bibliography,
            cm_sans: false,
            optical_quad: false,
            heros: false,
            column,
            new_paragraph,
            cover_box,
            marker,
            short_display: false,
            color_box,
            box_tail: 0,
            spacing,
        })
    }
    pub(super) fn measure(&self) -> Option<u32> {
        self.column.map(|c| c.width).or(self.measure)
    }
    pub(super) fn picture_area(&self) -> Option<(f32, f32)> {
        // A raster image occupies a whole number of bp. Do not let
        // rounding place a full-width figure outside a fractional column.
        let width = self.measure()? / 1000;
        let height = self.bottom.checked_sub(self.top)? / 1000;
        Some((width as f32, height as f32))
    }
    pub(super) fn same_column(self, other: Self) -> bool {
        self.column == other.column
    }
    pub(super) fn place(self, p: &mut Paragraph, default_dx: i32, sheet: (f32, f32)) -> i32 {
        let Some(col) = self.column else {
            return default_dx;
        };
        let x = (col.x + 500) / 1000;
        p.slide.as_mut().unwrap().panel = Some(super::super::Panel {
            id: x as usize,
            x,
            y: 0,
            width: ((col.width + 500) / 1000).min((sheet.0 as u32).saturating_sub(x)),
            height: sheet.1 as u32,
            wrap: false,
        });
        col.x as i32 - (1000 * x) as i32
    }
    pub(super) fn sizes(&self, p: &Paragraph) -> (i32, i32) {
        if self.side == 'h' {
            if self.color_box.is_some_and(|b| b.normal_title) {
                return self.font(self.class as i32);
            }
            // \usebeamerfont*{block title} selects \large inside the
            // title box. Its outer paragraph uses the surrounding size.
            let title = match self.class {
                8000 | 9000 => 10000,
                12000 => 14400,
                _ => 12000,
            };
            let outside = p
                .runs
                .iter()
                .filter_map(|run| run.size)
                .find(|v| (4.0..=48.0).contains(v))
                .map_or(self.class as i32, |n| (n * 1000.).round() as i32);
            return (title, self.font(outside).1);
        }
        // The size at paragraph end determines baselineskip. A scoped
        // size on the first word can still change the line's ink height.
        if self.spacing.ambient != 0 {
            return self.font(self.spacing.ambient * 1000);
        }
        let size = p
            .runs
            .iter()
            .filter(|r| matches!(r.content, super::Content::Text))
            .filter_map(|r| r.size)
            .find(|v| (4.0..=48.0).contains(v))
            .map_or(self.class as i32, |n| (n * 1000.).round() as i32);
        self.font(size)
    }
    pub(super) fn run_size(self, size: Option<f32>, default: f32) -> f32 {
        if self.side == 'h' {
            return default;
        }
        size.filter(|s| (4.0..=48.0).contains(s))
            .map_or(default, |s| {
                self.font((s * 1000.).round() as i32).0 as f32 * 0.001 * PT as f32
            })
    }
    fn font(&self, size: i32) -> (i32, i32) {
        // size8/9.clo (extsizes) and size12.clo set a different
        // baseline even for several identical point sizes.
        match (self.class, size) {
            (8000, 10000) => return (10000, 10950),
            (8000, 11000) => return (10950, 12000),
            (9000, 8000) => return (8000, 9000),
            (9000, 9000) => return (9000, 10950),
            (9000, 11000) => return (10950, 13000),
            (12000, 12000) => return (12000, 14500),
            _ => {}
        }
        match size {
            11000 => (10950, 13600),
            14000 => (14400, 18000),
            17000 => (17280, 22000),
            21000 => (20740, 25000),
            22000 | 25000 => (24880, 30000),
            12000 => (12000, 14000),
            10000 => (10000, 12000),
            9000 => (9000, 11000),
            8000 => (8000, 9500),
            7000 => (7000, 8000),
            6000 => (6000, 7000),
            _ => (size, size * 6 / 5),
        }
    }
    pub(super) fn marker_raise(self) -> f32 {
        if self.spacing.depth > 1 { 1.5 } else { 1.25 }
    }
    pub(super) fn projected_size(self) -> f32 {
        // size8.clo through size12.clo, item projected is \tiny.
        if self.class < 11000 { 5. } else { 6. }
    }
    pub(super) fn list_quad(self) -> f32 {
        // The list margin and labelsep are in em. The sphere itself
        // scales with the x-height of the nominal size, not this quad.
        if self.optical_quad && self.in_list() {
            super::stock::sans_quad((self.class / 1000) as u8)
        } else {
            self.quad()
        }
    }
    pub(super) fn in_list(self) -> bool {
        self.spacing.depth > 0
    }
    pub(super) fn indent(self) -> f32 {
        2. * f32::from(self.spacing.depth.max(1))
    }
    fn ex_ratio(self) -> f64 {
        if self.heros {
            0.524
        } else if self.cm_sans {
            4. / 9.
        } else {
            0.52832
        }
    }
    fn square_inset(self) -> Option<u64> {
        self.color_box
            .filter(|b| b.square)
            .map(|_| (750. * self.ex_ratio() * f64::from(self.quad()) * PT).round() as u64)
    }
    // Beamer evaluates colsep* when opening and again when closing
    // the \vbox. The latter ex is measured in the title's own face.
    pub(super) fn title_padding(&mut self, p: &Paragraph) {
        if self.side == 'h'
            && let Some(top) = self.square_inset()
        {
            let bold = p
                .runs
                .iter()
                .find(|r| matches!(r.content, super::Content::Text))
                .is_some_and(|r| r.face == 1);
            let ex = match (bold, self.heros, self.cm_sans) {
                (true, true, _) => 0.540,
                (true, _, true) => 0.458,
                _ => self.ex_ratio(),
            };
            let bottom = (0.75 * f64::from(self.sizes(p).0) * ex * PT).round() as u64;
            self.box_tail = bottom.saturating_sub(top);
        }
    }
    pub(super) fn quad(self) -> f32 {
        if self.class == 11000 {
            10.95
        } else {
            self.class as f32 * 0.001
        }
    }
}
/// size10.clo and size11.clo override the Beamer 3pt list spacing for
/// small and footnotesize. Adjacent items add itemsep and parsep.
fn list_gap(setting: Setting, lead: u64) -> u64 {
    match (setting.class, lead) {
        (11000, 11955) => 5978,
        (11000, 10959) | (10000, 10959) => 3985,
        _ => 2989,
    }
}

/// Natural length and finite shrink, in thousandths of a PDF point.
/// size10.clo and size11.clo reset these at normal, small and footnote
/// sizes. Larger sizes inherit the class's normal display skips.
fn display_gap(class: u32, lead: u64, short: bool) -> (u64, u64) {
    let (normal, below_short) = match (class, lead) {
        (8000, 6974) | (9000, 7970) => ((3985, 1993), (2491, 996)),
        (8000, 7970) | (9000, 8966) => ((4981, 1993), (2989, 1993)),
        (8000 | 9000, _) => ((7970, 3985), (4981, 2989)),
        (12000, 11955) => ((9963, 4981), (5978, 2989)),
        (12000, 13549) => ((10959, 5978), (6476, 2989)),
        (12000, _) => ((11955, 6974), (6476, 2989)),
        (11000, 10959) => ((7970, 3985), (3985, 1993)),
        (11000, 11955) => ((9963, 4981), (5978, 2989)),
        (11000, _) => ((10959, 5978), (6476, 2989)),
        (_, 9465) => ((5978, 3985), (2989, 1993)),
        (_, 10959) => ((8468, 3985), (3985, 1993)),
        _ => ((9963, 4981), (5978, 2989)),
    };
    if short { below_short } else { normal }
}

fn alignment_advance(occupied: u64, lead: u64, quad: f32) -> u64 {
    // The alignment strut is rounded to .001 em, then height and
    // depth are rounded independently to .001 bp. Do not let those
    // roundings turn an exact baseline skip into an extra lineskip.
    let rounding = (0.5 * quad).ceil() as u64 + 1;
    if occupied > lead + rounding {
        occupied + 996
    } else {
        lead
    }
}

#[test]
fn rounded_strut_keeps_the_baseline_but_a_tall_formula_gets_lineskip() {
    assert_eq!(alignment_advance(8369 + 3587, 11955, 9.963), 11955);
    assert_eq!(alignment_advance(14944 + 3587, 11955, 9.963), 19527);
}

#[test]
fn display_skips_track_the_class_even_when_the_baseline_is_the_same() {
    assert_eq!(display_gap(11000, 10959, false), (7970, 3985));
    assert_eq!(display_gap(10000, 10959, false), (8468, 3985));
    assert_eq!(display_gap(10000, 9465, true), (2989, 1993));
    assert_eq!(display_gap(11000, 11955, true), (5978, 2989));
    assert_eq!(display_gap(11000, 17933, true), (6476, 2989));
    assert_eq!(display_gap(11000, 17933, false), (10959, 5978));
}

#[test]
fn final_display_keeps_its_glue_and_shrink_exactly_once() {
    let mut layout = Cursor {
        base: 27098,
        depth: 5216,
        below_display: Some(display_gap(11000, 13549, true)),
        ..Default::default()
    };
    assert_eq!(layout.frame_extent(), (38790, 2989));
    layout.below_display = None;
    assert_eq!(layout.frame_extent(), (32314, 0));
}

#[test]
fn text_height_and_foot_rule_limit_stay_separate() {
    let read =
        |spec: &str| Setting::read(&mut spec.split_whitespace(), 10000, (453.5433, 255.1181));
    let flow = read("width 410000 rule 244020 43000 236960 t 0 0 178583 l").unwrap();
    assert_eq!(flow.before, 178583);
    assert_eq!(flow.bottom, 236960);
    assert_eq!(flow.foot_rule, Some(244020));
    assert!(read("43000 236960 t 0 0 255119 l").is_err());
    assert!(read("43000 236960 t 0 0 -64001 l").is_err());
    assert!(read("rule bogus 43000 236960 t 0 0 0 l").is_err());
}

#[test]
fn paragraph_breaks_and_column_positions_are_independent() {
    let read = |tail: &str| {
        let spec = format!("0 230000 c 0 0 0 l {tail}");
        Setting::read(&mut spec.split_whitespace(), 11000, (453.5433, 255.1181))
    };
    let legacy = read("1 t 11 25000 192000").unwrap();
    let explicit = read("new-par 1 t 11 25000 192000").unwrap();
    assert!(explicit.new_paragraph && !legacy.new_paragraph);
    assert!(explicit.same_column(legacy));
    assert!(read("new-par new-par").is_err());
    assert_eq!(
        read("new-par column-skip -1250 1 T 11 25000 192000")
            .unwrap()
            .column
            .unwrap()
            .before,
        -1250
    );
    assert!(read("column-skip 64001 1 t 11 25000 192000").is_err());
    assert!(read("column-skip -1").is_err());
}

const PT: f64 = 72. / 72.27;
fn em(v: f32) -> u64 {
    (v * 1000.).round() as u64
}
fn setting(p: &Paragraph) -> Setting {
    p.slide_format.unwrap().flow.unwrap()
}
#[derive(Default)]
struct Cursor {
    base: u64,
    depth: u64,
    after: u64,
    side: char,
    empty_heading: bool,
    level: u8,
    below_display: Option<(u64, u64)>,
    shrink: u64,
    after_shrink: u64,
    initial: i64,
    // Delay the final balanced skip until there is another paragraph.
    // Minipages discard that glue, and adjacent boxes share the skip.
    panel: Option<(u64, i64)>,
    plain: bool,
}
impl Cursor {
    fn leave_panel(&mut self) {
        if let Some((pitch, parskip)) = self.panel.take() {
            // Restoring prevdepth changes the reference baseline, not
            // the physical extent of the box we just painted.
            let depth = pitch * 3 / 10;
            self.base =
                (self.base + self.depth + pitch / 2 - depth).saturating_add_signed(-parskip);
            self.depth = depth;
        }
    }
    fn frame_extent(&self) -> (u64, u64) {
        // A display at the end of the frame still contributes its
        // \belowdisplayskip to the vbox used for centring. Earlier
        // displays transfer it to the next paragraph in add().
        let (gap, shrink) = self.below_display.unwrap_or_default();
        (
            self.base + self.depth + self.after + gap,
            self.shrink + self.after_shrink + shrink,
        )
    }
    fn add(
        &mut self,
        p: &mut Paragraph,
        r: &Row,
        first: bool,
        continuation: u64,
        next_list_pitch: Option<u64>,
    ) {
        let flow = setting(p);
        let normal = (f64::from(flow.font(flow.class as i32).1) * PT).round() as u64;
        let mut lead = p.line_pitch.map_or(normal, |v| u64::from(v.get()));
        let item = p.slide_format.unwrap().hang > 0.;
        let (up, depth) = (r.up, r.down);
        if !first {
            self.base += continuation;
            self.depth = depth;
            return;
        }
        if let Some(row) = p.slide_alignment.filter(|row| !row.first) {
            // amsmath uses \openup\jot: normal lines get one jot on
            // their baseline skip, tall rows get it on their lineskip.
            let advance = alignment_advance(self.depth + up, lead, p.composition.quad);
            self.base += advance + (f64::from(row.jot) * PT).round() as u64;
            self.depth = depth;
            p.slide_format.as_mut().unwrap().baseline = self.base.min(u32::MAX as u64) as u32;
            return;
        }
        // Beamer's \bibitem puts a raised hyperlink target on the
        // opening line, followed by a quarter-em deep label box.
        let (up, depth) = if flow.side == 'w' && item {
            let size = p.composition.quad;
            (up.max(em(1.5 * size)), depth.max(em(0.25 * size)))
        } else {
            (up, depth)
        };
        let center = flow.side == 'c' || flow.side == 'r';
        let boxed = p.callouts.iter().any(|layer| layer.balanced_start);
        if !boxed {
            self.leave_panel();
        }
        let block = matches!(flow.side, 'h' | 'p');
        let spacing = flow.spacing;
        // A display or a continuation paragraph does not end its item.
        let level = if item {
            spacing.depth.max(1)
        } else {
            spacing.depth
        };
        let mut before = 0;
        self.shrink += u64::from(flow.before_shrink);
        let mut skip = i64::from(flow.before) + std::mem::take(&mut self.initial);
        // The following parent item already carries its own itemsep.
        if self.level > level && !item {
            before += self.after;
            self.shrink += self.after_shrink;
        }
        if item {
            if let Some(sep) = flow.bibliography {
                if flow.side == 'y' {
                    // natbib uses a hanging paragraph, zero parsep and the
                    // class's normal itemsep even at \footnotesize.
                    if self.side == 'y' {
                        before += if sep == 0 {
                            self.shrink += 2989;
                            2989
                        } else {
                            (f64::from(sep) * f64::from(p.composition.quad) * flow.ex_ratio())
                                .round() as u64
                        };
                    } else {
                        before += match (flow.class, lead) {
                            (11000, 11955) => 5978,
                            (11000, 10959) | (10000, 10959) => 3985,
                            _ => 2989,
                        };
                    }
                } else if self.side == 'w' {
                    // thebibliography resets topsep and itemsep, keeping
                    // the current size's parsep and a local itemsep in ex.
                    let gap = match (flow.class, lead) {
                        (11000, 11955) => 2989,
                        (11000, 10959) | (10000, 10959) => 1993,
                        _ => 0,
                    };
                    before += gap
                        + (f64::from(sep) * f64::from(p.composition.quad) * flow.ex_ratio()).round()
                            as u64;
                }
            } else if let Some((amount, mm)) = spacing.itemsep
                && self.level >= level
            {
                let parse = match (flow.class, lead) {
                    (11000, 11955) => 2989,
                    (11000, 10959) | (10000, 10959) => 1993,
                    _ => 0,
                };
                let unit = if mm {
                    72. / 25.4
                } else {
                    f64::from(p.composition.quad) * flow.ex_ratio()
                };
                skip += parse + (f64::from(amount) * unit).round() as i64;
                if parse > 0 {
                    self.shrink += 996;
                }
            } else if spacing.depth > 0 {
                skip += i64::from(if self.level < level {
                    spacing.before
                } else {
                    spacing.between
                });
                self.shrink += u64::from(spacing.shrink[usize::from(self.level >= level)]);
            } else {
                before += list_gap(flow, lead);
            }
        }
        // A minipage resets parskip. Inside a list LaTeX uses its
        // parsep instead, already included in the item spacing.
        // A display at frame start opens an empty paragraph. Following
        // text resumes the existing paragraph and does not add parskip.
        let inset = flow.square_inset();
        let color_body = inset.is_some() && flow.side == 'p' && self.side == 'h';
        let starts_paragraph = color_body
            || self.side == '\0'
            || flow.new_paragraph
            || !p.display_math && flow.side != 'd' && self.below_display.is_none();
        if starts_paragraph
            && (!item || self.level == 0)
            && flow.column.is_none()
            && !block
            && !p.callouts.iter().any(|layer| layer.balanced())
        {
            skip += i64::from(spacing.parskip);
        }
        if let Some(pitch) = next_list_pitch {
            lead = pitch;
        }
        if matches!(self.side, 'c' | 'r') && !center || self.side == 'p' && flow.side != 'p' {
            before += self.after;
            self.shrink += self.after_shrink;
        }
        let center_shrink = if flow.class == 11000 { 4981 } else { 3985 };
        let center_gap = if flow.class == 11000 { 8966 } else { 7970 };
        if center {
            if self.side != flow.side {
                before += center_gap;
                self.shrink += center_shrink;
            }
            lead = lead.min(normal);
        }
        if flow.side == 'h' {
            // The default block template inserts \medskipamount
            // (6pt minus 2pt) above and \smallskipamount below.
            before += 5978;
            self.shrink += 1993;
        }
        let mut height = up;
        if color_body {
            // In the default template two adjacent backgrounds overlap
            // by .5pt. The body's -.75ex and top colsep* cancel, with a
            // zero-depth vbox starting a new baseline grid.
            before += (self.depth + inset.unwrap()).saturating_sub(498);
            self.depth = 0;
        } else if flow.side == 'p' && self.side == 'h' {
            // Default block body's leading empty box has a -.25ex skip.
            height = (lead as f64 - f64::from(p.composition.quad) * 0.25 * flow.ex_ratio() * 1000.)
                .round()
                .max(up as f64) as u64;
        }
        let preceding = self.below_display.take();
        if let Some((gap, shrink)) = preceding {
            before += gap;
            self.shrink += shrink;
        }
        if p.display_math || flow.side == 'd' {
            // A second display has no text in front of it. Retain the
            // first display's below skip and use zero above the second.
            if starts_paragraph {
                // TeX starts an empty line before a display entered in
                // vertical mode. It has zero depth and no text to clear.
                before += if self.depth > lead {
                    self.depth + 996
                } else {
                    lead
                };
                self.depth = 0;
            }
            let short = p.slide_alignment.is_none()
                && (starts_paragraph || preceding.is_some() || flow.short_display);
            // A raw \fontsize command sets the baseline without running
            // the class's \small or \footnotesize display-skip reset.
            let skip_lead = if p.explicit_pitch().is_some() {
                normal
            } else {
                lead
            };
            let (gap, shrink) = display_gap(flow.class, skip_lead, short);
            if !short {
                before += gap;
                self.shrink += shrink;
            }
            self.below_display = Some((gap, shrink));
        }
        // beamerbaseboxes.sty: 4 bp above the heading, a transition
        // (-1 + 6 - .5 pt), 2 pt of padding in the lower vbox, then
        // .5 pt and 2 bp beneath its final baseline and depth.
        let advance = if flow.cover_box {
            // A title page begins with an empty vbox. Each color box
            // clears the preceding depth and adds one point of lineskip.
            let start = if self.side == '\0' && !self.plain {
                normal
            } else {
                0
            };
            start + self.depth + 996 + up
        } else if boxed && self.side != '\0' {
            // The half-baseline gap is measured from at least 0.3 lines
            // below the preceding baseline. No interline glue follows.
            let reference = if self.panel.is_some() {
                self.depth
            } else {
                self.depth.max(normal * 3 / 10)
            };
            reference + normal / 2 + height
        } else if let Some(inset) = inset
            && flow.side == 'h'
        {
            self.depth + 996 + inset + up
        } else if color_body {
            if self.depth + height > lead {
                self.depth + height + 996
            } else {
                lead
            }
        } else if flow.color_box.is_some() && flow.side == 'h' {
            self.depth + 996 + 4000 + up
        } else if flow.color_box.is_some() && flow.side == 'p' && self.side == 'h' {
            // A zero-width heading has no 6pt transition or -.5pt
            // adjustment. Its blank 1.5pt top is filled by the body.
            let gap = if self.empty_heading { 996 } else { 6476 };
            self.depth.max(1494) + gap + up
        } else if self.side == '\0'
            && (self.plain || flow.column.is_some_and(|column| column.align == 'T'))
        {
            // Both a plain frame and a capital-T column start the
            // first line with \nointerlineskip.
            height
        } else if self.depth + height > lead {
            self.depth + height + if self.side == '\0' && center { 0 } else { 996 }
        } else {
            lead
        };
        self.base = (self.base + advance + before).saturating_add_signed(skip);
        p.slide_format.as_mut().unwrap().baseline = self.base.min(u32::MAX as u64) as u32;
        self.depth = depth;
        let rounded = flow.color_box.is_some_and(|b| !b.square) && flow.side == 'p';
        self.after_shrink = if level > 0 {
            u64::from(spacing.shrink[2])
        } else if center {
            center_shrink
        } else {
            0
        };
        self.after = if spacing.depth > 0 {
            spacing.after.max(0) as u64
        } else if item && flow.bibliography.is_none() {
            list_gap(flow, lead)
        } else if center {
            center_gap
        } else if rounded {
            5487
        } else if block {
            2989
        } else {
            0
        };
        self.level = level;
        self.panel = p
            .callouts
            .iter()
            .any(|layer| layer.balanced_end)
            .then_some((normal, i64::from(spacing.parskip)));
        self.empty_heading = flow.side == 'h' && up == 0 && depth == 0;
        self.side = flow.side;
    }
    fn append(&mut self, ps: &mut [Paragraph], rows: &[Row], shrink: &mut [u64]) {
        let mut prev = None;
        let mut baseline = 0;
        let mut through = 0;
        for (idx, r) in rows.iter().enumerate() {
            if idx < through {
                continue;
            }
            if let Some(cell) = ps[r.paragraph].slide_cell.as_ref() {
                let id = cell.id;
                through = idx + 1;
                while through < rows.len()
                    && ps[rows[through].paragraph]
                        .slide_cell
                        .as_ref()
                        .is_some_and(|c| c.id == id)
                {
                    through += 1;
                }
                self.tabular(ps, &rows[idx..through], shrink);
                prev = None;
                continue;
            }
            // Entering a sublist selects its body font before TeX
            // finishes the paragraph containing the parent label.
            let depth = setting(&ps[r.paragraph]).spacing.depth;
            let next_pitch = rows
                .get(idx + 1)
                .map(|row| &ps[row.paragraph])
                .filter(|p| depth > 0 && setting(p).spacing.depth > depth)
                .and_then(|p| p.line_pitch)
                .map(|lead| u64::from(lead.get()));
            self.add(
                &mut ps[r.paragraph],
                r,
                prev != Some(r.paragraph),
                r.baseline.saturating_sub(baseline),
                next_pitch,
            );
            self.base += r.extra;
            // Close the colour box only after its last wrapped line.
            // Its trailing display glue and padding belong to its height.
            let style = setting(&ps[r.paragraph]);
            if style.side == 'h' && rows.get(idx + 1).is_none_or(|n| n.paragraph != r.paragraph) {
                self.base += style.box_tail;
            }
            if style.side == 'p'
                && let Some(inset) = style.square_inset()
                && rows.get(idx + 1).is_none_or(|next| {
                    let next = setting(&ps[next.paragraph]);
                    next.side != 'p' || next.color_box != style.color_box
                })
            {
                let below = self.below_display.take().map_or(0, |(n, _)| n);
                self.base += std::mem::take(&mut self.depth) + below + inset;
                self.after = 2989;
                self.after_shrink = 996;
                ps[r.paragraph]
                    .slide_format
                    .as_mut()
                    .unwrap()
                    .flow
                    .as_mut()
                    .unwrap()
                    .box_tail = below;
            }
            if let Some(v) = shrink.get_mut(r.paragraph) {
                *v = self.shrink;
            }
            baseline = r.baseline;
            prev = Some(r.paragraph);
        }
    }
}
fn minipages(layout: &mut Cursor, ps: &mut [Paragraph], rows: &[Row], group: Column) {
    layout.leave_panel();
    let (size, pitch) = setting(&ps[rows[0].paragraph]).font(i32::from(group.em) * 1000);
    let ex = f64::from(size) * PT * setting(&ps[rows[0].paragraph]).ex_ratio();
    let mut up = 0;
    let mut down = 0;
    let mut columns = Vec::new();
    let mut at = 0;
    while at < rows.len() {
        let first = rows[at].paragraph;
        let key = setting(&ps[first]).column;
        let mut next = at + 1;
        while next < rows.len() && setting(&ps[rows[next].paragraph]).column == key {
            next += 1;
        }
        let last = rows[next - 1].paragraph;
        // Discard the first row's implicit leading but retain an explicit
        // skip *inside* this minipage. A skip before the set belongs to
        // the parent cursor and must move all columns by the same amount.
        let flow = setting(&ps[first]);
        let before = i64::from(flow.before);
        // Beamer opens the minipage with \leavevmode. Both a list and
        // the default block's \par\vskip\medskipamount end that empty
        // paragraph. Keep their vertical glue and use the empty line as
        // the reference baseline for 't'. Painted boxes own their inset.
        let starts_in_vertical_mode = (flow.spacing.depth > 0
            && ps[first].slide_format.unwrap().hang > 0.)
            || (flow.side == 'h' && flow.color_box.is_none());
        let balanced =
            group.align == 'T' && ps[first].callouts.iter().any(|layer| layer.balanced_start);
        // The initial negative ex in a top-aligned minipage is cancelled
        // by the first box's addvspace, leaving only half a baseline.
        let inset = if balanced {
            before + (f64::from(pitch) * PT / 2.).round() as i64
        } else {
            before
        };
        let mut cell = Cursor {
            initial: -before,
            ..Cursor::default()
        };
        cell.append(ps, &rows[at..next], &mut []);
        let ascent = rows[at].up;
        let leading = if starts_in_vertical_mode {
            -inset
        } else {
            i64::from(ps[first].slide_format.unwrap().baseline) - ascent as i64 - inset
        };
        // A minipage discards its final glue, including a list's topsep.
        let height = (cell.base + cell.depth).saturating_add_signed(-leading);
        let pivot = match group.align {
            'T' if balanced => 0,
            'T' => ex.round() as u64,
            't' if starts_in_vertical_mode => 0,
            't' => ascent,
            'b' => height.saturating_sub(cell.depth),
            _ => height / 2 + (f64::from(size) * PT * 0.25).round() as u64,
        };
        // Top-aligned text may hang above its reference point. A painted
        // frame must clear the preceding row all the way to its top edge.
        if group.align != 'T' || !ps[first].callouts.is_empty() {
            up = up.max(pivot)
        }
        down = down.max(height.saturating_sub(pivot));
        columns.push((first..=last, leading + pivot as i64));
        at = next;
    }
    layout.base = (layout.base + layout.after + {
        let lead = (f64::from(pitch) * PT).round() as u64;
        if layout.depth + up > lead {
            layout.depth + up + 996
        } else {
            lead
        }
    })
    .saturating_add_signed(std::mem::take(&mut layout.initial) + i64::from(group.before));
    layout.depth = down;
    layout.shrink += layout.after_shrink;
    layout.after_shrink = 0;
    layout.after = 0;
    layout.below_display = None;
    layout.level = 0;
    layout.side = 'l';
    for (range, offset) in columns {
        for p in &mut ps[range] {
            let style = p.slide_format.as_mut().unwrap();
            style.baseline = (layout.base + u64::from(style.baseline))
                .saturating_add_signed(-offset)
                .min(u32::MAX as u64) as u32;
        }
    }
}
pub(super) fn stack(
    ps: &mut [Paragraph],
    rows: &[Row],
    width: f32,
    height: f32,
    foot: f32,
    extra: [u64; 2],
) -> bool {
    let Some(first) = ps[0].slide_format.and_then(|v| v.flow) else {
        return false;
    };
    if ps
        .iter()
        .any(|p| p.slide_format.is_none_or(|s| s.flow.is_none()))
    {
        return false;
    }
    let top = u64::from(first.top);
    let flowing = ps[0].slide_breaks.is_some();
    let bottom = u64::from(first.bottom).min((height * 1000.).round() as u64);
    // TeX can report an overfull frame even though the last line fits
    // above the footline. Keep its original type size when the divider
    // gives us an explicit ink boundary. Stretch still uses the text box.
    let edge = u64::from(first.foot_rule.unwrap_or(first.bottom)).min(em(height));
    // beamerbaseframe.sty begins the frame with a negative parskip,
    // including when the first box is a set of columns.
    let start = top + if first.align == 't' { 5669 } else { 0 };
    let mut layout = Cursor {
        base: start,
        initial: -i64::from(first.spacing.parskip),
        plain: first.bottom == (height * 1000.).round() as u32,
        ..Default::default()
    };
    let mut pos = 0;
    let mut shrink = vec![0; ps.len()];
    // Independent minipages share the tallest column's height. Only then
    // is the enclosing vertical glue shared by the whole frame.
    while pos < rows.len() {
        let group = setting(&ps[rows[pos].paragraph]).column;
        if let Some(group) = group {
            let mut end = pos + 1;
            while end < rows.len()
                && setting(&ps[rows[end].paragraph])
                    .column
                    .is_some_and(|c| c.group == group.group)
            {
                end += 1;
            }
            minipages(&mut layout, ps, &rows[pos..end], group);
            for r in &rows[pos..end] {
                shrink[r.paragraph] = layout.shrink;
            }
            pos = end;
        } else {
            let mut end = pos + 1;
            while end < rows.len() && setting(&ps[rows[end].paragraph]).column.is_none() {
                end += 1;
            }
            layout.append(ps, &rows[pos..end], &mut shrink);
            pos = end;
        }
        if !flowing && layout.base > edge + layout.shrink {
            return false;
        }
    }
    if flowing {
        let limit = if ps[0].slide_counter.is_some() || layout.plain {
            bottom
        } else {
            bottom.min(em(height - foot))
        };
        return pagination::split(ps, rows, &shrink, start, limit, [width, height], extra);
    }
    // A vbox with a negative glue ratio uses the finite minus components
    // of topsep, itemsep, parsep and display skips before scaling the frame.
    let (used, capacity) = layout.frame_extent();
    // A trailing list/center skip can run out of the frame without
    // moving any ink. TeX clamps the finite glue ratio to one in this
    // case. Only rescale if the actual last box would cross the boundary.
    if layout.base + layout.depth > edge + layout.shrink {
        return false;
    }
    let excess = used.saturating_sub(bottom).min(capacity);
    let free = bottom.saturating_sub(used);
    let stretch = u64::from(first.total);
    for (p, amount) in ps.iter_mut().zip(shrink) {
        let style = p.slide_format.as_mut().unwrap();
        let fill = style.flow.unwrap().fill;
        // The default Beamer skip is 1fill : 1.5fill. Each explicit
        // \vfill in the body contributes another unit of the same order.
        let fill = u64::from(fill).min(stretch);
        let shift = match first.align {
            't' => free * fill / (1 + stretch),
            'b' => free * (1 + fill) / (1 + stretch),
            's' => free * fill / stretch.max(1),
            _ => free * (2 + 2 * fill) / (5 + 2 * stretch),
        };
        let reduce = if excess == 0 {
            0
        } else {
            ((amount * excess + capacity / 2) / capacity) as u32
        };
        style.baseline = style.baseline.saturating_sub(reduce) + shift as u32;
        if let Some(cell) = p.slide_cell.as_mut() {
            for rule in &mut cell.rules {
                rule.y += style.baseline as f32 * 0.001;
            }
        }
    }
    layers(ps, rows, width);
    true
}

// Draw the upper and lower parts once per block, from the actual wrapped
// lines after minipage alignment and frame glue have been resolved.
fn layers(ps: &mut [Paragraph], rows: &[Row], sheet_width: f32) {
    let mut last = None;
    let mut blank = None;
    let mut start = 0;
    while start < rows.len() {
        let r = &rows[start];
        let index = r.paragraph;
        let f = setting(&ps[index]);
        let Some(block) = f.color_box else {
            start += 1;
            last = None;
            blank = None;
            continue;
        };
        let header = f.side == 'h';
        let mut end = start + 1;
        let mut para = start;
        while end < rows.len() {
            let q = setting(&ps[rows[end].paragraph]);
            if q.color_box != Some(block) || q.side != f.side || q.column != f.column {
                break;
            }
            if rows[end].paragraph != rows[para].paragraph {
                para = end;
            }
            end += 1;
        }
        let up = r.up;
        let row = &rows[end - 1];
        let p = &ps[row.paragraph];
        let down = row.down;
        let first = u64::from(ps[index].slide_format.unwrap().baseline);
        let base = u64::from(p.slide_format.unwrap().baseline)
            + row.baseline.saturating_sub(rows[para].baseline);
        if header && up == 0 && down == 0 && end == start + 1 {
            blank = Some(first.saturating_sub(3000));
            last = None;
            start = end;
            continue;
        }
        let inset = f.square_inset();
        let top = if let Some(pad) = inset {
            if header {
                first.saturating_sub(up + pad)
            } else {
                last.unwrap_or_else(|| first.saturating_sub(up + pad))
            }
        } else if header {
            blank = None;
            first.saturating_sub(up + 3000)
        } else if let Some(top) = blank.take() {
            let style = ps[index].slide_format.as_mut().unwrap();
            style
                .flow
                .as_mut()
                .unwrap()
                .color_box
                .as_mut()
                .unwrap()
                .unlabelled = true;
            top
        } else {
            last.unwrap_or_else(|| first.saturating_sub(up + 1993))
        };
        let bottom = if let Some(pad) = inset {
            base + down + pad + setting(&ps[row.paragraph]).box_tail
        } else if header {
            base + down.max(1494) + 1993
        } else {
            base + down + 3498
        };
        let (left, width) = f
            .column
            .map_or((block.left, block.width), |c| (c.x, c.width));
        let pad = inset.unwrap_or(4000) as f32 * 0.001;
        let x = (left as f32 * 0.001 - pad).max(0.);
        let width = (width as f32 * 0.001 + 2. * pad).min(sheet_width - x);
        if top < bottom && width > 0. {
            ps[index].slide_format.as_mut().unwrap().layer = Some(super::Layer {
                x,
                y: top as f32 * 0.001,
                width,
                height: (bottom - top) as f32 * 0.001,
            });
        }
        last = header.then_some(if inset.is_some() {
            bottom.saturating_sub(498)
        } else {
            bottom + 2491
        });
        start = end;
    }
}
