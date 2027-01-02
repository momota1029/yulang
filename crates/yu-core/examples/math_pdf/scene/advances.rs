//! Measure horizontal math in the original units of a TeX font.
//! The drawing stream places nodes in thousandths of an em. Summing the
//! rounded advances of every atom can change the winning TeX line break.
use super::{Cluster, Item, Mark, Node, Object, Paragraph, Scene, Table};

#[derive(Clone, Copy)]
struct Advance {
    edge: i32,
    width: f64,
    size: u16,
}

// Standard LaTeX script and scriptscript sizes. The optical design alone
// cannot distinguish 10 and 10.95 pt, but their script scales differ.
// Return the font, text and script points, and expected parent scale.
fn script(design: usize, size: u16) -> Option<(usize, f64, f64, u16)> {
    Some(match (design, size) {
        (1, 833) => (0, 6., 5., 1000),
        (2, 714) => (0, 7., 5., 1000),
        (3, 750) => (1, 8., 6., 1000),
        (3, 625) => (0, 8., 5., 750),
        (4, 667) => (1, 9., 6., 1000),
        (4, 556) => (0, 9., 5., 667),
        (5, 700) => (2, 10., 7., 1000),
        (5, 500) => (0, 10., 5., 700),
        (5, 731) => (3, 10.95, 8., 1000),
        (5, 548) => (1, 10.95, 6., 731),
        (6, 667) => (3, 12., 8., 1000),
        (6, 500) => (1, 12., 6., 667),
        _ => return None,
    })
}

fn optical(design: usize, size: u16) -> Option<(usize, f64)> {
    if size == 1000 {
        return Some((design, 1.));
    }
    let (font, base, points, _) = script(design, size)?;
    Some((font, points / base))
}

fn scaled(value: f64, size: u16) -> i32 {
    (value.round() * f64::from(size) / 1000.).round() as i32
}

impl Advance {
    fn beside(left: Option<Self>, x: i32, right: Self) -> Option<Self> {
        let origin = if let Some(left) = left {
            if left.size != right.size {
                return None;
            }
            // Inside an intact formula these skips keep their natural
            // widths. At a breakable inline operator the composer instead
            // gets separate boxes and drops the skip at a line break.
            let gap = match x.checked_sub(left.edge)? {
                0 => 0.,
                _ if right.size != 1000 => return None,
                167 => 1000. / 6.,
                222 => 4000. / 18.,
                278 => 5000. / 18.,
                _ => return None,
            };
            left.width + gap
        } else if right.size == 1000 {
            // A stacked subformula supplies its own measured advance.
            f64::from(x)
        } else {
            return None;
        };
        Some(Self {
            edge: x.checked_add(right.edge)?,
            width: origin + right.width,
            size: right.size,
        })
    }

    fn read(
        nodes: &[Node],
        prior: &[Option<Self>],
        tables: &[Table],
        design: usize,
    ) -> Option<Self> {
        match nodes[prior.len()].item {
            Item::Leaf(Mark::Glyph(face, slot, size, cluster)) => {
                let (font, scale) = optical(design, size)?;
                let width = tables.get(face)?.inline_advance(slot, font)?;
                let mut glyph = Self {
                    edge: scaled(width, size),
                    width: width * scale,
                    size,
                };
                match cluster {
                    Cluster::Single | Cluster::FallbackOffset(_) => {}
                    // tex_dots packs three glyphs and two thin skips in
                    // one drawing node. In scripts the skips disappear.
                    Cluster::Ellipsis(_, step) => {
                        let step = i32::from(step);
                        let gap = match (size, step - glyph.edge) {
                            (1000, 167) => 1000. / 6.,
                            (_, 0) if size != 1000 => 0.,
                            _ => return None,
                        };
                        glyph.edge += 2 * step;
                        glyph.width = 3. * glyph.width + 2. * gap;
                    }
                    _ => return None,
                }
                Some(glyph)
            }
            Item::Blank => Some(Self {
                edge: 0,
                width: 0.,
                size: 1000,
            }),
            Item::Shift(pos) if pos.x == 0 => prior[pos.id],
            Item::Paint(id, _) => prior[id],
            Item::Pair(a, b) if a.x == 0 && a.y == 0 && b.y == 0 && b.x > 0 => {
                Self::beside(prior[a.id], b.x, prior[b.id]?)
            }
            Item::Pair(a, b) if a.y == 0 && b.y != 0 => {
                let small = prior[b.id]?;
                let (_, base, _, parent) = script(design, small.size)?;
                // limits() rounds the common center up and each half-width
                // down. The drawing can therefore gain a unit for every
                // odd-width operator. TeX measures the wider box exactly.
                // Check both shifts before reusing that width for a display.
                if parent == 1000
                    && let Some(main) = prior[a.id]
                    && main.size == parent
                    && main.edge > 0
                    && small.edge > 0
                {
                    let center = main.edge.max(small.edge).checked_add(1)? / 2;
                    if a.x == center - main.edge / 2 && b.x == center - small.edge / 2 {
                        return Some(Self {
                            edge: a
                                .x
                                .checked_add(main.edge)?
                                .max(b.x.checked_add(small.edge)?),
                            width: main.width.max(small.width),
                            size: parent,
                        });
                    }
                }
                if a.x != 0 || b.x <= 0 {
                    return None;
                }
                // scripts() attaches the upper script first, then the
                // lower one to the same nucleus. Both end in a single
                // 0.5pt \scriptspace, including in nested scripts.
                let (root, upper) = match nodes[a.id].item {
                    Item::Pair(l, r) if b.y > 0 && r.y < 0 && prior[r.id]?.size == small.size => {
                        // Reading the upper pair already checked both offsets.
                        (l.id, Some(prior[a.id]?))
                    }
                    _ => (a.id, None),
                };
                let Item::Leaf(Mark::Glyph(face, slot, _, Cluster::Single)) = nodes[root].item
                else {
                    return None;
                };
                let main = prior[root]?;
                if main.size != parent {
                    return None;
                }
                let (font, scale) = optical(design, main.size)?;
                let italic = if b.y > 0 {
                    tables.get(face)?.inline_italic(slot, font)?
                } else {
                    0.
                };
                if b.x != main.edge - scaled(italic, main.size) {
                    return None;
                }
                let mut result = Self {
                    edge: b
                        .x
                        .checked_add(small.edge)?
                        .checked_add((500_f64 / base).round() as i32)?,
                    width: main.width - italic * scale + small.width + 500. / base,
                    size: main.size,
                };
                if let Some(top) = upper {
                    result.edge = result.edge.max(top.edge);
                    result.width = result.width.max(top.width);
                }
                Some(result)
            }
            _ => None,
        }
    }
}

// Translate the same horizontal tree that we measured, keeping its ink,
// order and vertical offsets. Opaque operands such as scripts and stretched
// delimiters retain the drawing stream's original coordinates.
fn horizontal(
    nodes: &[Node],
    measured: &[Option<Advance>],
    root: usize,
    x: f64,
    positions: &mut Vec<f64>,
    stack: &mut Vec<(usize, f64)>,
) -> Option<()> {
    stack.push((root, x));
    while let Some((id, x)) = stack.pop() {
        let line = measured[id]?;
        match nodes[id].item {
            Item::Leaf(Mark::Glyph(_, _, 1000, Cluster::Single)) => positions.push(x),
            Item::Paint(child, _) => stack.push((child, x)),
            Item::Pair(a, b) if a.x == 0 && a.y == 0 && b.y == 0 && b.x > 0 => {
                // Advance::beside has already restored the exact mu skip.
                stack.push((b.id, x + line.width - measured[b.id]?.width));
                stack.push((a.id, x));
            }
            _ => return None,
        }
    }
    Some(())
}

fn positions(
    nodes: &[Node],
    measured: &[Option<Advance>],
    obj: Object,
    display: bool,
) -> Option<(f64, Box<[f64]>)> {
    let edge = i32::try_from(obj.width).ok()?;
    let mut xs = Vec::new();
    let mut stack = Vec::new();
    if let Some(a) = measured[obj.id] {
        if a.edge != edge || a.size != 1000 || nodes[obj.id].leaves < 2 {
            return None;
        }
        horizontal(nodes, measured, obj.id, 0., &mut xs, &mut stack)?;
        return Some((a.width, xs.into_boxed_slice()));
    }
    if !display {
        return None;
    }
    // matrix_rows builds a gathered column by shifting each row to
    // half its spare width, then centering the stack on the math axis.
    // Verify that shape, including every rounded shift, before using the
    // fractional widths. An aligned or multi-column matrix must keep its
    // original alignment tabs.
    let Item::Shift(top) = nodes[obj.id].item else {
        return None;
    };
    if top.x != 0 {
        return None;
    }
    let mut id = top.id;
    let mut rows = Vec::new();
    let mut widest = 0;
    let mut width = 0_f64;
    let mut last_y = i32::MAX;
    loop {
        let (row, above) = match nodes[id].item {
            Item::Pair(a, b) if a.x == 0 && a.y == 0 && b.x == 0 && b.y > 0 && b.y < last_y => {
                last_y = b.y;
                (b.id, Some(a.id))
            }
            _ => (id, None),
        };
        let Item::Shift(cell) = nodes[row].item else {
            return None;
        };
        let a = measured[cell.id]?;
        if cell.y != 0 || a.size != 1000 || a.edge > edge || cell.x != (edge - a.edge) / 2 {
            return None;
        }
        widest = widest.max(a.edge);
        width = width.max(a.width);
        rows.push((cell.id, a.width));
        let Some(next) = above else {
            break;
        };
        id = next;
    }
    if rows.len() < 2 || widest != edge {
        return None;
    }
    for (id, row_width) in rows.into_iter().rev() {
        horizontal(
            nodes,
            measured,
            id,
            (width - row_width) / 2.,
            &mut xs,
            &mut stack,
        )?;
    }
    Some((width, xs.into_boxed_slice()))
}

impl Scene {
    pub(super) fn inline_advances(&mut self, paragraphs: &mut [Paragraph], tables: &[Table]) {
        let Some(style) = self.book.as_ref().and_then(|b| b.composition.as_ref()) else {
            return;
        };
        // Scene IDs are topologically ordered. Process each shared node
        // at most once per design, without recursing down long formulae.
        let mut cache: [_; 7] = std::array::from_fn(|_| Vec::new());
        for p in paragraphs {
            let precise = p.ptex_math();
            let display = p.display_math;
            p.measure_dvi_math(style, |obj, design, pt| {
                let list = &mut cache[design];
                self.nodes.get(obj.id)?;
                while list.len() <= obj.id {
                    let a = Advance::read(&self.nodes, list, tables, design);
                    list.push(a);
                }
                if precise && let Some((width, xs)) = positions(&self.nodes, list, obj, display) {
                    self.exact_x.insert(obj.id, xs);
                    return Some((width as f32, false));
                }
                let a = list[obj.id]?;
                // An alternate alphabet, a stretched fence or a script
                // can intentionally use another logical width.
                if a.size != 1000 || u32::try_from(a.edge).ok()? != obj.width {
                    return None;
                }
                // At a breakable operator the operands can be single
                // characters. TeX scales the width and italic correction
                // separately before computing the line's glue ratio.
                if precise
                    && let Item::Leaf(Mark::Glyph(face, slot, _, Cluster::Single)) =
                        self.nodes[obj.id].item
                    && let Some(italic) = tables.get(face)?.inline_italic(slot, design)
                {
                    let em = (f64::from(pt) * 65536.).round();
                    let glyph = (a.width - italic) * em / 1000.;
                    let advance = glyph.floor() + (italic * em / 1000.).floor();
                    // The italic correction is a kern. Only the glyph
                    // width is rounded by the driver instead of TeX.
                    return Some(((advance * 1000. / em) as f32, glyph.round() > glyph.floor()));
                }
                Some((a.width as f32, false))
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::Placement;
    use super::*;

    #[test]
    fn centered_limits_keep_the_grid_edge_and_measure_the_wider_box() {
        let measure = |x, dx, edge, width| {
            let at = |id, x, y| Placement { id, x, y };
            let node = |item| Node { item, leaves: 1 };
            let nodes = [
                node(Item::Blank),
                node(Item::Blank),
                node(Item::Pair(at(0, x, 0), at(1, dx, 650))),
            ];
            let prior = [
                Some(Advance {
                    edge: 1389,
                    width: 1388.89,
                    size: 1000,
                }),
                Some(Advance {
                    edge,
                    width,
                    size: 700,
                }),
            ];
            Advance::read(&nodes, &prior, &[], 5).map(|a| (a.edge, a.width))
        };
        assert_eq!(measure(1, 102, 1186, 1186.15), Some((1390, 1388.89)));
        assert_eq!(measure(350, 0, 2088, 2088.78), Some((2088, 2088.78)));
        assert!(measure(1, 101, 1186, 1186.15).is_none());
    }

    #[test]
    fn fractional_advances_survive_horizontal_lists_and_centered_rows() {
        let at = |id, x, y| Placement { id, x, y };
        let node = |item, leaves| Node { item, leaves };
        let glyph = |slot| node(Item::Leaf(Mark::Glyph(0, slot, 1000, Cluster::Single)), 1);
        let mut nodes = [
            glyph(0),
            glyph(1),
            node(Item::Pair(at(0, 0, 0), at(1, 778, 0)), 2),
            node(Item::Shift(at(2, 0, 0)), 2),
            node(Item::Shift(at(1, 389, 0)), 1),
            node(Item::Pair(at(3, 0, 0), at(4, 0, 1500)), 3),
            node(Item::Shift(at(5, 0, -760)), 3),
        ];
        let advance = |edge, width| {
            Some(Advance {
                edge,
                width,
                size: 1000,
            })
        };
        let mut widths = vec![advance(500, 500.25), advance(375, 374.75)];
        while widths.len() < nodes.len() {
            widths.push(Advance::read(&nodes, &widths, &[], 5));
        }
        let obj = Object {
            id: 2,
            width: 1153,
            up: 700,
            down: 200,
        };
        let (width, xs) = positions(&nodes, &widths, obj, false).unwrap();
        let next = 500.25 + 5000. / 18.;
        assert!((width - next - 374.75).abs() < 1e-9);
        assert!((xs[1] - next).abs() < 1e-9);
        let stack = Object { id: 6, ..obj };
        assert!(positions(&nodes, &widths, stack, false).is_none());
        let (total, xs) = positions(&nodes, &widths, stack, true).unwrap();
        assert_eq!(width, total);
        assert!((xs[2] - next / 2.).abs() < 1e-9);
        // A non-centering shift must be respected, even with the same text.
        nodes[4].item = Item::Shift(at(1, 0, 0));
        assert!(positions(&nodes, &widths, stack, true).is_none());
    }
}
