//! Positioning and connectors for editable, text-bearing TikZ nodes.
//! Measurements come from the same paragraphs as the print and hit maps.
//! Coordinates are PDF points, positive down. The metadata uses integer
//! millipoints, including signed coordinates and interline adjustments.
use super::super::{DiagramPath, runs::Shaped};
use super::{BlockStyle, PT, PageStyle, Paragraph, Role, Row, table::Placement};
use std::{collections::BTreeMap, sync::Arc};

#[derive(Clone, Copy, PartialEq)]
pub struct Pen {
    pub radius: f32,
    pub width: f32,
    pub ink: [u8; 3],
    pub fill: Option<[u8; 3]>,
}
#[derive(Clone, Copy, PartialEq)]
pub enum Position {
    At(P, f32),
    Baseline(P),
    Pin(P, P, f32),
    Relative(usize, P, f32),
    OnEdge(usize, f32),
    Matrix(usize, usize, P, f32),
    Along(usize, f32),
}
#[derive(PartialEq)]
pub struct Node {
    first: usize,
    pub pos: Position,
    pub lines: Vec<(u8, f32)>,
    pub pad: Option<f32>,
    pub min: P,
    pub pen: Pen,
}
#[derive(PartialEq, Clone, Copy)]
pub enum Tip {
    Standard,
    Stealth,
    ComputerModern,
}
#[derive(PartialEq)]
pub enum Path {
    Edge(usize, usize, u8, f32, Pen, Tip),
    Arrow(usize, usize, u8, f32, f32, P, Pen),
    Panel(P, P, Pen),
    Canvas(P),
    Segment(P, P, bool, Pen),
    Quadratic(P, P, P, Pen),
    Circle(P, f32, Pen),
    Trace(P, P, f32, u8, Pen),
    Brace(P, P, f32, f32, Pen),
}
#[derive(PartialEq)]
struct Plan {
    start: usize,
    nodes: Vec<Node>,
    paths: Vec<Path>,
}

#[derive(Clone, PartialEq)]
pub(super) struct Label {
    plan: Arc<Plan>,
    pub size: u8,
}
pub(super) struct Builder(Plan);

struct Input<'a>(std::str::SplitAsciiWhitespace<'a>);
type Parsed<T> = Result<T, &'static str>;
const INVALID: &str = "invalid diagram specification";
impl<'a> Input<'a> {
    fn word(&mut self) -> Parsed<&'a str> {
        self.0.next().ok_or(INVALID)
    }
    fn number(&mut self, lo: i32, hi: i32) -> Parsed<i32> {
        self.word()?
            .parse()
            .ok()
            .filter(|n| (lo..=hi).contains(n))
            .ok_or(INVALID)
    }
    fn dim(&mut self) -> Parsed<f32> {
        Ok(self.number(-2_000_000, 2_000_000)? as f32 * 0.001)
    }
    fn point(&mut self) -> Parsed<P> {
        Ok([self.dim()?, self.dim()?])
    }
    fn index(&mut self) -> Parsed<usize> {
        Ok(self.number(0, 95)? as usize)
    }
    fn pen(&mut self) -> Parsed<Pen> {
        let rgb = |v: i32| [(v >> 16) as u8, (v >> 8) as u8, v as u8];
        let radius = self.number(0, 144000)? as f32 * 0.001;
        let width = self.number(0, 12000)? as f32 * 0.001;
        let ink = rgb(self.number(0, 0xffffff)?);
        let f = self.number(-1, 0xffffff)?;
        Ok(Pen {
            radius,
            width,
            ink,
            fill: (f >= 0).then(|| rgb(f)),
        })
    }
}

/// Parse one imported drawing without measuring, reshaping, or running TeX.
pub fn diagram(paths: &str, labels: &[&str]) -> Parsed<(Vec<Path>, Vec<Node>)> {
    let mut builder = Builder::read(0, paths)?;
    for (i, text) in labels.iter().enumerate() {
        builder.node(i, text)?;
    }
    let Plan { paths, nodes, .. } = builder.0;
    for path in &paths {
        if let Path::Edge(a, b, ..) | Path::Arrow(a, b, ..) = *path
            && (a >= nodes.len() || b >= nodes.len())
        {
            return Err(INVALID);
        }
    }
    Ok((paths, nodes))
}

impl Builder {
    pub fn read(start: usize, text: &str) -> Parsed<Self> {
        let mut paths = vec![];
        for part in text.split('|') {
            if paths.len() == 96 {
                return Err(INVALID);
            }
            let mut s = Input(part.split_ascii_whitespace());
            paths.push(match s.word()? {
                shape @ ("line" | "stealth") => Path::Edge(
                    s.index()?,
                    s.index()?,
                    s.number(0, 7)? as u8,
                    (s.number(-75000, 75000)? as f32 * 0.001).to_radians(),
                    s.pen()?,
                    if shape == "stealth" {
                        Tip::Stealth
                    } else {
                        Tip::Standard
                    },
                ),
                "arrow" => Path::Arrow(
                    s.index()?,
                    s.index()?,
                    s.number(0, 15)? as u8,
                    (s.number(-75000, 75000)? as f32 * 0.001).to_radians(),
                    s.dim()?,
                    s.point()?,
                    s.pen()?,
                ),
                "trace" => Path::Trace(
                    s.point()?,
                    s.point()?,
                    s.number(0, 144000)? as f32 * 0.001,
                    s.number(0, 3)? as u8,
                    s.pen()?,
                ),
                "brace" => Path::Brace(
                    s.point()?,
                    s.point()?,
                    s.number(1, 144000)? as f32 * 0.001,
                    s.dim()?,
                    s.pen()?,
                ),
                "box" => Path::Panel(s.point()?, s.point()?, s.pen()?),
                "canvas" if paths.is_empty() => Path::Canvas([
                    s.number(1, 2_000_000)? as f32 * 0.001,
                    s.number(1, 2_000_000)? as f32 * 0.001,
                ]),
                "segment" => Path::Segment(s.point()?, s.point()?, s.number(0, 1)? != 0, s.pen()?),
                "quadratic" => Path::Quadratic(s.point()?, s.point()?, s.point()?, s.pen()?),
                "circle" => {
                    Path::Circle(s.point()?, s.number(1, 1_000_000)? as f32 * 0.001, s.pen()?)
                }
                _ => return Err(INVALID),
            });
            if s.0.next().is_some() {
                return Err(INVALID);
            }
        }
        Ok(Self(Plan {
            start,
            nodes: vec![],
            paths,
        }))
    }
    pub fn node(&mut self, first: usize, text: &str) -> Parsed<()> {
        let mut s = Input(text.split_ascii_whitespace());
        let plan = &mut self.0;
        if plan.nodes.len() == 64 {
            return Err(INVALID);
        }
        let mode = s.word()?;
        let pos = match mode {
            "matrix" => Position::Matrix(
                s.number(0, 23)? as usize,
                s.number(0, 23)? as usize,
                [
                    s.number(0, 288000)? as f32 * 0.001,
                    s.number(0, 288000)? as f32 * 0.001,
                ],
                s.number(0, 144000)? as f32 * 0.001,
            ),
            "along" => {
                let index = s.index()?;
                if !matches!(plan.paths.get(index), Some(Path::Arrow(..))) {
                    return Err(INVALID);
                }
                Position::Along(index, s.number(-1, 1)? as f32)
            }
            "pin" => Position::Pin(
                s.point()?,
                [s.number(-1, 1)? as f32, s.number(-1, 1)? as f32],
                (s.number(-180000, 180000)? as f32 * 0.001).to_radians(),
            ),
            "baseline" => Position::Baseline(s.point()?),
            "at" | "west" | "east" => Position::At(
                s.point()?,
                match mode {
                    "west" => 1.,
                    "east" => -1.,
                    _ => 0.,
                },
            ),
            "right" | "left" | "above" | "below" => {
                let index = s.index()?;
                if index >= plan.nodes.len() {
                    return Err(INVALID);
                }
                let dir = match mode {
                    "right" => [1., 0.],
                    "left" => [-1., 0.],
                    "above" => [0., -1.],
                    _ => [0., 1.],
                };
                Position::Relative(index, dir, s.dim()?)
            }
            "labelabove" | "labelbelow" => {
                let index = s.index()?;
                if !matches!(plan.paths.get(index), Some(Path::Edge(..))) || s.dim()? != 0. {
                    return Err(INVALID);
                }
                Position::OnEdge(index, if mode == "labelabove" { -1. } else { 1. })
            }
            _ => return Err(INVALID),
        };
        let min = s.point()?;
        let pad = s.number(-1, 144000)?;
        let pad = (pad >= 0).then_some(pad as f32 * 0.001);
        let pen = s.pen()?;
        let mut lines = vec![];
        while s.0.clone().next().is_some() {
            if lines.len() >= 12 {
                return Err(INVALID);
            }
            lines.push((
                s.number(5, 48)? as u8,
                s.number(-72000, 288000)? as f32 * 0.001,
            ));
        }
        if lines.is_empty() {
            return Err(INVALID);
        }
        plan.nodes.push(Node {
            first,
            pos,
            lines,
            pad,
            min,
            pen,
        });
        Ok(())
    }
    pub fn finish(self, end: usize, blocks: &mut BTreeMap<usize, BlockStyle>) {
        // If a user splits a label mid-edit keep all the paragraphs
        // visible. Do not assign another node's text to a missing line.
        let plan = Arc::new(self.0);
        let mut index = plan.start;
        for node in &plan.nodes {
            if node.first != index {
                return;
            }
            index += node.lines.len();
        }
        if index != end
            || blocks
                .range(plan.start..end)
                .any(|(_, b)| b.role != Role::Body)
        {
            return;
        }
        for node in &plan.nodes {
            for (i, &(size, _)) in node.lines.iter().enumerate() {
                let b = blocks.entry(node.first + i).or_default();
                b.role = Role::Node;
                b.label = Some(Label {
                    plan: plan.clone(),
                    size,
                });
            }
        }
    }
}

type P = [f32; 2];
fn add([x, y]: P, [u, v]: P) -> P {
    [x + u, y + v]
}
fn mul([x, y]: P, s: f32) -> P {
    [x * s, y * s]
}
fn sub(a: P, b: P) -> P {
    add(a, mul(b, -1.))
}
fn angle(t: f32) -> P {
    [t.cos(), t.sin()]
}
fn mean(a: P, b: P) -> P {
    mul(add(a, b), 0.5)
}

#[derive(Default, Clone, Copy)]
struct Rect {
    c: P,
    half: P,
}
impl Rect {
    fn low(self) -> P {
        sub(self.c, self.half)
    }
    fn high(self) -> P {
        add(self.c, self.half)
    }
    fn outer(self, d: f32) -> Self {
        Self {
            c: self.c,
            half: add(self.half, [d, d]),
        }
    }
    fn border(self, a: f32) -> P {
        let [x, y] = angle(a);
        add(
            self.c,
            mul(
                [x, y],
                (self.half[0] / x.abs().max(1e-6)).min(self.half[1] / y.abs().max(1e-6)),
            ),
        )
    }
    fn union(self, other: Self) -> Self {
        let [x, y] = self.low();
        let [u, v] = self.high();
        let a = [x.min(other.low()[0]), y.min(other.low()[1])];
        let b = [u.max(other.high()[0]), v.max(other.high()[1])];
        Self {
            c: mean(a, b),
            half: mul(sub(b, a), 0.5),
        }
    }
}

fn rotate([x, y]: P, angle: f32) -> P {
    let (s, c) = angle.sin_cos();
    [c * x - s * y, s * x + c * y]
}
pub(in super::super) fn turned_bounds(turn: Option<(f32, f32, f32)>, bounds: [f32; 4]) -> [f32; 4] {
    let Some((cx, cy, angle)) = turn else {
        return bounds;
    };
    let [x, y, u, v] = bounds;
    let center = [cx, cy];
    let c = add(center, rotate(sub(mean([x, y], [u, v]), center), angle));
    let region = footprint(
        Rect {
            c,
            half: [(u - x).abs() * 0.5, (v - y).abs() * 0.5],
        },
        angle,
    );
    let [x, y] = region.low();
    let [u, v] = region.high();
    [x, y, u, v]
}

fn footprint(r: Rect, angle: f32) -> Rect {
    let (s, c) = angle.sin_cos();
    let [x, y] = r.half;
    Rect {
        c: r.c,
        half: [x * c.abs() + y * s.abs(), x * s.abs() + y * c.abs()],
    }
}

fn brace(a: P, b: P, h: f32, raise: f32) -> Vec<P> {
    let [dx, dy] = sub(b, a);
    let distance = dx.hypot(dy);
    let mid = distance * 0.5;
    let r = h.min(mid * 0.5);
    let angle = dy.atan2(dx);
    let point = |x, y| add(a, rotate([x, -raise - h * y], angle));
    let mut pts = Vec::with_capacity(46);
    let mut cubic = |a: P, u: P, v: P, b: P| {
        for n in 0..=10 {
            let t = n as f32 / 10.;
            let s = 1. - t;
            pts.push(add(
                add(mul(a, s * s * s), mul(u, 3. * s * s * t)),
                add(mul(v, 3. * s * t * t), mul(b, t * t * t)),
            ));
        }
    };
    cubic(
        point(0., 0.),
        point(0.15 * r, 0.3),
        point(0.5 * r, 0.5),
        point(r, 0.5),
    );
    cubic(
        point(mid - r, 0.5),
        point(mid - 0.5 * r, 0.5),
        point(mid - 0.15 * r, 0.7),
        point(mid, 1.),
    );
    cubic(
        point(mid, 1.),
        point(mid + 0.15 * r, 0.7),
        point(mid + 0.5 * r, 0.5),
        point(mid + r, 0.5),
    );
    cubic(
        point(distance - r, 0.5),
        point(distance - 0.5 * r, 0.5),
        point(distance - 0.15 * r, 0.3),
        point(distance, 0.),
    );
    pts
}

// The tip is a native filled path. Shorten the centre line so that its
// square end never projects through the point of the arrow.
fn latex_tip(out: &mut Vec<DiagramPath>, a: P, b: P, length: f32, pen: Pen) -> P {
    let v = sub(a, b);
    let width = v[0].hypot(v[1]);
    if width < 0.01 || length == 0. {
        return b;
    }
    let back = mul(v, length.min(width) / width);
    let point = |x: f32, y: f32| add(b, add(mul(back, x), mul([-back[1], back[0]], y)));
    let path = vec![
        b,
        point(1., 0.375),
        point(0.87, 0.19),
        point(0.82, 0.),
        point(0.87, -0.19),
        point(1., -0.375),
    ];
    out.push(
        Pen {
            width: 0.,
            fill: Some(pen.ink),
            ..pen
        }
        .path(path, true),
    );
    point(0.85, 0.)
}

impl Position {
    fn rotation(self) -> f32 {
        if let Position::Pin(_, _, theta) = self {
            theta
        } else {
            0.
        }
    }
}

struct Item {
    rect: Rect,
    pad: f32,
    baselines: Vec<f32>,
}
impl Pen {
    fn path(self, points: Vec<P>, closed: bool) -> DiagramPath {
        DiagramPath {
            points,
            closed,
            width: self.width,
            ink: self.ink,
            fill: self.fill,
            dash: None,
        }
    }
    fn panel(self, rect: Rect, out: &mut Vec<DiagramPath>) {
        if (self.width == 0. && self.fill.is_none()) || rect.half.contains(&0.) {
            return;
        }
        let r = self.radius.min(rect.half[0]).min(rect.half[1]);
        let [x, y] = rect.low();
        let [u, v] = rect.high();
        let mut points = vec![];
        if r > 0. {
            for (i, c) in [
                [u - r, v - r],
                [x + r, v - r],
                [x + r, y + r],
                [u - r, y + r],
            ]
            .into_iter()
            .enumerate()
            {
                for j in 0..=10 {
                    points.push(add(
                        c,
                        mul(angle((i * 10 + j) as f32 * std::f32::consts::PI / 20.), r),
                    ));
                }
            }
        } else {
            points = vec![[x, y], [u, y], [u, v], [x, v]];
        }
        out.push(self.path(points, true));
    }
}

fn tip(out: &mut Vec<DiagramPath>, end: P, toward: P, pen: Pen) {
    let d = sub(toward, end);
    let len = d[0].hypot(d[1]);
    if len < 0.5 {
        return;
    }
    let back = mul(d, ((3. * PT + pen.width * 3.).min(len * 0.5)) / len);
    let normal = mul([-back[1], back[0]], 0.355);
    let base = add(end, back);
    let points = vec![
        end,
        add(base, normal),
        add(end, mul(back, 0.77)),
        sub(base, normal),
    ];
    out.push(
        Pen {
            width: 0.,
            fill: Some(pen.ink),
            ..pen
        }
        .path(points, true),
    );
}

// tikz-cd's "cm to" selects PGF's Computer Modern Rightarrow.
// The two halves are cubic curves. Their physical dimensions are
// multiples of the line width, also for shifted and reversed arrows.
fn cm_tip(out: &mut Vec<DiagramPath>, end: P, toward: P, pen: Pen) -> P {
    let d = sub(toward, end);
    let len = d[0].hypot(d[1]);
    if len < 0.01 || pen.width == 0. {
        return end;
    }
    let back = mul(d, pen.width / len);
    let normal = [-back[1], back[0]];
    let apex = add(end, mul(back, 0.5));
    let points = (-10i32..=10)
        .map(|k| {
            let t = k.abs() as f32 / 10.;
            let s = 1. - t;
            let cubic =
                |a: f32, b: f32, c: f32| 3. * s * s * t * a + 3. * s * t * t * b + t * t * t * c;
            let x = 5.2 * cubic(0.41019, 0.81731, 1.);
            let y = k.signum() as f32 * 12. * cubic(0.05833333, 0.2, 0.5);
            add(add(apex, mul(back, x)), mul(normal, y))
        })
        .collect();
    out.push(pen.path(points, false));
    add(end, back)
}

// PGF's original lowercase stealth tip uses multiples of .28 pt
// plus .3 times the pen width. Its notch is also the shaft endpoint.
fn stealth_tip(out: &mut Vec<DiagramPath>, end: P, toward: P, pen: Pen) -> P {
    let d = sub(toward, end);
    let len = d[0].hypot(d[1]);
    if len < 0.01 {
        return end;
    }
    let unit = mul(d, (0.28 * PT + 0.3 * pen.width) / len);
    let base = add(end, mul(unit, 8.));
    let normal = mul([-unit[1], unit[0]], 4.);
    let notch = add(end, mul(unit, 5.));
    let fill = Pen {
        width: 0.,
        fill: Some(pen.ink),
        ..pen
    };
    out.push(fill.path(vec![end, add(base, normal), notch, sub(base, normal)], true));
    notch
}

fn edge(
    out: &mut Vec<DiagramPath>,
    from: Rect,
    to: Rect,
    flags: u8,
    bend: f32,
    pen: Pen,
    head: Tip,
) -> P {
    let diff = sub(to.c, from.c);
    let theta = diff[1].atan2(diff[0]);
    let a = from.border(theta + bend);
    let b = to.border(theta - bend + std::f32::consts::PI);
    let diff = sub(b, a);
    // TikZ's in/out angles are relative to the line of centres.
    let length = diff[0].hypot(diff[1]) * 0.3915;
    let u = add(a, mul(angle(theta + bend), length));
    let v = sub(b, mul(angle(theta - bend), length));
    let pos = |t: f32| {
        let s = 1. - t;
        add(
            add(mul(a, s * s * s), mul(u, 3. * s * s * t)),
            add(mul(v, 3. * s * t * t), mul(b, t * t * t)),
        )
    };
    if flags & 8 != 0 {
        return pos(0.5);
    }
    let mut points = if bend == 0. {
        vec![a, b]
    } else {
        (0..=40).map(|i| pos(i as f32 / 40.)).collect()
    };
    let tip_end = |out: &mut Vec<DiagramPath>, p, q| match head {
        Tip::ComputerModern => cm_tip(out, p, q, pen),
        Tip::Stealth => stealth_tip(out, p, q, pen),
        Tip::Standard => p,
    };
    if flags & 1 != 0 {
        *points.last_mut().unwrap() = tip_end(out, b, v);
    }
    if flags & 2 != 0 {
        points[0] = tip_end(out, a, u);
    }
    let mut path = pen.path(points, false);
    if flags & 4 != 0 {
        path.dash = Some([3. * PT, 3. * PT]);
    }
    out.push(path);
    if head == Tip::Standard && flags & 1 != 0 {
        tip(out, b, v, pen);
    }
    if head == Tip::Standard && flags & 2 != 0 {
        tip(out, a, u, pen);
    }
    pos(0.5)
}

fn draw(
    plan: &Plan,
    js: &PageStyle,
    rows: &mut [Row],
    shaped: &[Shaped],
    scale: f32,
    width: f32,
) -> Option<()> {
    let length = |r: &Row| {
        let g = &shaped[r.paragraph].glyphs;
        (g.position(r.glyphs.end) - g.position(r.glyphs.start)) as f32 * scale
    };
    let mut items: Vec<Item> = vec![];
    let mut paths = vec![];
    let mut bounds: Option<Rect> = None;
    let mut include = |r: Rect| bounds = Some(bounds.map_or(r, |a| a.union(r)));
    for node in &plan.nodes {
        let start = node.first - plan.start;
        let lines = rows.get(start..start + node.lines.len())?;
        let mut baselines = vec![];
        let mut max_width = 0f32;
        let mut y = 0.;
        let mut depth = 0.;
        // A TikZ node uses one alignment box. Local size changes in
        // braces affect the glyph metrics but not the interline pitch.
        for (i, r) in lines.iter().enumerate() {
            if r.paragraph != node.first + i {
                return None;
            }
            let rise = r.up as f32 * 0.001;
            let step = if depth + rise > js.leading {
                depth + rise + PT
            } else {
                js.leading
            };
            y += if i == 0 {
                rise
            } else {
                (step + node.lines[i].1).max(depth + rise)
            };
            depth = r.down as f32 * 0.001;
            max_width = max_width.max(length(r));
            baselines.push(y);
        }
        let height = y + depth;
        let pad = node.pad.unwrap_or(js.em / 3.);
        let pad_y = match node.pos {
            Position::Matrix(_, _, _, h) => h,
            _ => pad,
        };
        let half = [
            (0.5 * max_width + pad).max(node.min[0] * 0.5),
            (height * 0.5 + pad_y).max(node.min[1] * 0.5),
        ];
        for v in &mut baselines {
            *v -= height * 0.5;
        }
        let d = node.pen.width * 0.5;
        let c = match node.pos {
            Position::Pin(p, dir, theta) => {
                // TikZ defaults outer sep to half the current line width,
                // including on text-only nodes whose border is invisible.
                let sep = if d > 0. { d } else { 0.02 * js.em };
                add(
                    p,
                    rotate([dir[0] * (half[0] + sep), dir[1] * (half[1] + sep)], theta),
                )
            }
            Position::At(p, anchor) => add(p, [anchor * (half[0] + d), 0.]),
            // A picture's put command anchors the first text baseline,
            // independent of the current height of an edited expression.
            Position::Baseline(p) => add(p, [0.5 * max_width, -baselines[0]]),
            Position::Relative(index, dir, gap) => {
                let base = items
                    .get(index)?
                    .rect
                    .outer(plan.nodes[index].pen.width * 0.5);
                let delta = add(add(base.half, half), [gap + d, gap + d]);
                add(base.c, [dir[0] * delta[0], dir[1] * delta[1]])
            }
            Position::OnEdge(..) | Position::Along(..) | Position::Matrix(..) => [0.; 2],
        };
        let rect = Rect { c, half };
        if !matches!(
            node.pos,
            Position::OnEdge(..) | Position::Along(..) | Position::Matrix(..)
        ) {
            include(footprint(rect.outer(d), node.pos.rotation()));
        }
        items.push(Item {
            rect,
            pad: d,
            baselines,
        });
    }
    // The matrix aligns cell baselines, using the widest entry in
    // each column and maximum height and depth in each row.
    let mut cols = [0f32; 24];
    let mut above = [0f32; 24];
    let mut below = [0f32; 24];
    for (item, node) in items.iter().zip(&plan.nodes) {
        if let Position::Matrix(r, c, _, _) = node.pos {
            let h = item.rect.half[1];
            cols[c] = cols[c].max(2. * item.rect.half[0]);
            above[r] = above[r].max(h + item.baselines[0]);
            below[r] = below[r].max(h - item.baselines[0]);
        }
    }
    for (item, node) in items.iter_mut().zip(&plan.nodes) {
        if let Position::Matrix(r, c, gap, _) = node.pos {
            let x = cols[..c].iter().sum::<f32>() + c as f32 * gap[0] + cols[c] * 0.5;
            let baseline = above[..=r].iter().sum::<f32>()
                + below[..r].iter().sum::<f32>()
                + r as f32 * gap[1];
            item.rect.c = [x, baseline - item.baselines[0]];
            include(item.rect);
        }
    }
    for path in &plan.paths {
        match *path {
            Path::Panel(a, b, pen) => {
                let d = mul(sub(a, b), 0.5);
                let rect = Rect {
                    c: mean(a, b),
                    half: [d[0].abs(), d[1].abs()],
                };
                include(rect.outer(pen.width * 0.5));
                pen.panel(rect, &mut paths);
            }
            Path::Trace(a, b, head, pattern, pen) => {
                let end = latex_tip(&mut paths, a, b, head, pen);
                let mut path = pen.path(vec![a, end], false);
                path.dash = match pattern {
                    1 => Some([3. * PT, 3. * PT]),
                    2 => Some([3. * PT, 2. * PT]),
                    3 => Some([3. * PT, 6. * PT]),
                    _ => None,
                };
                paths.push(path);
            }
            Path::Brace(a, b, h, raise, pen) => paths.push(pen.path(brace(a, b, h, raise), false)),
            Path::Segment(a, b, arrow, pen) => {
                paths.push(pen.path(vec![a, b], false));
                if arrow {
                    tip(&mut paths, b, a, pen);
                }
            }
            Path::Circle(c, radius, pen) => {
                let steps = ((radius * 100.).sqrt().ceil() as usize).clamp(24, 256);
                let points = (0..steps)
                    .map(|i| {
                        let t = std::f32::consts::TAU * i as f32 / steps as f32;
                        add(c, mul(angle(t), radius))
                    })
                    .collect();
                paths.push(pen.path(points, true));
            }
            Path::Quadratic(a, control, b, pen) => {
                let dd = add(sub(a, control), sub(b, control));
                let steps = ((dd[0].hypot(dd[1]) * 10.).sqrt().ceil() as usize).clamp(4, 256);
                let points = (0..=steps)
                    .map(|i| {
                        let t = i as f32 / steps as f32;
                        add(
                            add(mul(a, (1. - t).powi(2)), mul(control, 2. * t * (1. - t))),
                            mul(b, t * t),
                        )
                    })
                    .collect();
                paths.push(pen.path(points, false));
            }
            Path::Edge(..) | Path::Arrow(..) | Path::Canvas(_) => {}
        }
    }
    // A TikZ coordinate path can extend further than any of its
    // labels. Include the ink before centering the complete picture.
    for p in &paths {
        for &c in &p.points {
            include(Rect {
                c,
                half: [p.width * 0.5; 2],
            });
        }
    }
    for (item, node) in items.iter().zip(&plan.nodes) {
        if !matches!(node.pos, Position::OnEdge(..) | Position::Along(..)) {
            let start = paths.len();
            node.pen.panel(item.rect, &mut paths);
            let theta = node.pos.rotation();
            if theta != 0. {
                for path in &mut paths[start..] {
                    for pt in &mut path.points {
                        *pt = add(item.rect.c, rotate(sub(*pt, item.rect.c), theta));
                    }
                }
            }
        }
    }
    for (index, path) in plan.paths.iter().enumerate() {
        if let &Path::Arrow(a, b, flags, bend, shift, delta, pen) = path {
            let centered = |i: usize| {
                let it = items.get(i)?;
                let mut r = it.rect.outer(pen.width * 0.5);
                // tikz-cd uses an asymmetrical rectangle. East and west
                // are on the math axis even for cells with deep scripts.
                r.c[1] += it.baselines[0] - js.em * 0.25;
                Some(r)
            };
            let mut start = centered(a)?;
            let mut end = centered(b)?;
            let diff = sub(end.c, start.c);
            let theta = diff[1].atan2(diff[0]);
            let normal = [theta.sin(), -theta.cos()];
            let translate = add(delta, mul(normal, shift));
            for (i, rect, phi) in [
                (a, &mut start, theta + bend),
                (b, &mut end, theta - bend + std::f32::consts::PI),
            ] {
                let original = items[i].rect.outer(pen.width * 0.5);
                rect.half[1] = (if phi.sin() >= 0. {
                    original.high()[1] - rect.c[1]
                } else {
                    rect.c[1] - original.low()[1]
                })
                .max(0.001);
                rect.c = add(rect.c, translate);
            }
            let mid = edge(
                &mut paths,
                start,
                end,
                flags,
                bend,
                pen,
                Tip::ComputerModern,
            );
            for (item, spec) in items.iter_mut().zip(&plan.nodes) {
                if let Position::Along(k, side) = spec.pos
                    && index == k
                {
                    let mut pos = mid;
                    for i in 0..2 {
                        if normal[i].abs() > 0.01 {
                            pos[i] +=
                                side * normal[i].signum() * (item.rect.half[i] + pen.width * 0.5);
                        }
                    }
                    item.rect.c = pos;
                    include(item.rect.outer(item.pad));
                    spec.pen.panel(item.rect, &mut paths);
                }
            }
        }
        if let &Path::Edge(a, b, flags, angle, pen, head) = path {
            let node = |i: usize| items.get(i).map(|v| v.rect.outer(v.pad));
            let mid = edge(&mut paths, node(a)?, node(b)?, flags, angle, pen, head);
            for (item, spec) in items.iter_mut().zip(&plan.nodes) {
                if let Position::OnEdge(k, sign) = spec.pos
                    && index == k
                {
                    item.rect.c = add(mid, [0., sign * (item.rect.half[1] + item.pad)]);
                    include(item.rect.outer(item.pad));
                    spec.pen.panel(item.rect, &mut paths);
                }
            }
        }
    }
    // TeX reserves the declared picture rectangle. Labels may overhang,
    // and changing one of them must not recenter all the coordinates.
    let bounds = if let Some(Path::Canvas(size)) = plan.paths.first() {
        let half = mul(*size, 0.5);
        Rect { c: half, half }
    } else {
        bounds?
    };
    let declared = matches!(plan.paths.first(), Some(Path::Canvas(_)));
    if (!declared && 2. * bounds.half[0] > width + 0.2) || 2. * bounds.half[1] > js.height {
        return None;
    }
    // All labels on the same diagram share a page and reserve a single
    // block in the vertical list. The first baseline is the reference.
    let first = items.first()?;
    let origin = first.rect.c[1] + first.baselines[0];
    // An overfull fixed frame can extend beyond a narrow column. Keep
    // its paths and labels together instead of silently dropping the paths.
    let dx = if declared {
        (width * 0.5 - bounds.c[0]).max(0.)
    } else {
        width * 0.5 - bounds.c[0]
    };
    let up = ((origin - bounds.low()[1]) * 1000.).round() as u64;
    let down = ((bounds.high()[1] - origin) * 1000.).round() as u64;
    for path in &mut paths {
        for pt in &mut path.points {
            *pt = add(*pt, [dx, -origin]);
        }
    }
    for (item, node) in items.iter().zip(&plan.nodes) {
        for (i, baseline) in item.baselines.iter().enumerate() {
            let row = &mut rows[node.first - plan.start + i];
            row.inset = (dx + item.rect.c[0] - 0.5 * length(row)) / scale;
            let offset = ((item.rect.c[1] + baseline - origin) * 1000.).round() as i64;
            let continuation = row.paragraph != plan.start;
            let mut cell = Placement::graph(continuation, offset);
            let theta = node.pos.rotation();
            if theta != 0. {
                cell.turn = Some((0.5 * length(row), -*baseline, theta));
            }
            cell.label = Some((row.up, row.down));
            row.up = up;
            row.down = down;
            row.table = Some(Box::new(cell));
            if continuation {
                row.locked = true;
            }
        }
    }
    rows[0].table.as_mut()?.paths = Some(paths.into());
    Some(())
}

pub(in super::super) fn prepare(
    js: &PageStyle,
    ps: &[Paragraph],
    rows: &mut [Row],
    shaped: &[Shaped],
    scale: f32,
) {
    let label = |r: &Row| ps[r.paragraph].composition.label.as_ref();
    let mut i = 0;
    while i < rows.len() {
        let Some(first) = label(&rows[i]) else {
            i += 1;
            continue;
        };
        let mut end = i + 1;
        while end < rows.len()
            && label(&rows[end]).is_some_and(|n| Arc::ptr_eq(&n.plan, &first.plan))
        {
            end += 1;
        }
        let width = if js.columns && !ps[rows[i].paragraph].full_width {
            (js.width - js.gutter) / 2.
        } else {
            js.width
        };
        let _ = draw(&first.plan, js, &mut rows[i..end], shaped, scale, width);
        i = end;
    }
}
