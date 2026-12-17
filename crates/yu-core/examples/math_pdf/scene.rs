//! Immutable binary boxes. Node numbers are dense and all edges point backwards.
use super::measure::Table;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Mark {
    Glyph(usize, usize, u16),
    Stroke(i32, i32, i32),
}

#[derive(Clone, Copy)]
struct Placement {
    id: usize,
    x: i32,
    y: i32,
}

enum Item {
    Leaf(Mark),
    Pair(Placement, Placement),
}

struct Node {
    item: Item,
    leaves: usize,
}

pub struct Scene {
    nodes: Vec<Node>,
    roots: Vec<Placement>,
    pub leaves: usize,
}

impl Scene {
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    pub fn parse(commands: &str, tables: &[Table], limit: usize) -> Result<Self, String> {
        let mut scene = Self {
            nodes: vec![],
            roots: vec![],
            leaves: 0,
        };
        for (i, line) in commands.lines().enumerate() {
            scene
                .push(line, tables, limit)
                .map_err(|msg| format!("drawing command {}: {msg}", i + 1))?;
        }
        if scene.roots.is_empty() {
            return Err("no box placed".into());
        }
        Ok(scene)
    }

    fn push(&mut self, line: &str, tables: &[Table], limit: usize) -> Result<(), &'static str> {
        let mut words = line.split_whitespace();
        let op = words.next().ok_or("empty command")?;
        let mut number = || {
            words
                .next()
                .and_then(|w| w.parse::<i32>().ok())
                .ok_or("expected integer")
        };
        let index = |n| usize::try_from(n).map_err(|_| "negative index");
        let mut placed = || {
            let id = index(number()?)?;
            if id >= self.nodes.len() {
                return Err("box must already exist");
            }
            Ok(Placement {
                id,
                x: number()?,
                y: number()?,
            })
        };
        if op == "put" {
            let root = placed()?;
            self.leaves = self.leaves.saturating_add(self.nodes[root.id].leaves);
            if self.leaves > limit {
                return Err("too many visible marks");
            }
            self.roots.push(root);
        } else {
            let node = match op {
                "pair" => {
                    let a = placed()?;
                    let b = placed()?;
                    Node {
                        item: Item::Pair(a, b),
                        leaves: self.nodes[a.id]
                            .leaves
                            .saturating_add(self.nodes[b.id].leaves),
                    }
                }
                "glyph" | "sized" => {
                    let face = index(number()?)?;
                    let slot = index(number()?)?;
                    let size = if op == "sized" {
                        u16::try_from(number()?)
                            .ok()
                            .filter(|n| *n > 0)
                            .ok_or("invalid glyph size")?
                    } else {
                        1000
                    };
                    tables
                        .get(face)
                        .and_then(|t| t.glyphs.get(slot))
                        .ok_or("unmeasured glyph")?;
                    Node {
                        item: Item::Leaf(Mark::Glyph(face, slot, size)),
                        leaves: 1,
                    }
                }
                "stroke" => {
                    let (x, y, w) = (number()?, number()?, number()?);
                    if w <= 0 || (x == 0 && y == 0) {
                        return Err("empty stroke");
                    }
                    Node {
                        item: Item::Leaf(Mark::Stroke(x, y, w)),
                        leaves: 1,
                    }
                }
                _ => return Err("unknown drawing command"),
            };
            self.nodes.push(node);
        }
        if words.next().is_some() {
            return Err("extra arguments");
        }
        Ok(())
    }

    // No recursion, and no duplicated arrays of marks for intermediate boxes.
    pub fn visit(&self, mut draw: impl FnMut(i64, i64, Mark)) {
        let mut stack = Vec::new();
        for root in &self.roots {
            stack.push((root.id, i64::from(root.x), i64::from(root.y)));
            while let Some((id, x, y)) = stack.pop() {
                match self.nodes[id].item {
                    Item::Leaf(mark) => draw(x, y, mark),
                    Item::Pair(left, right) => {
                        for p in [right, left] {
                            stack.push((p.id, x + i64::from(p.x), y + i64::from(p.y)));
                        }
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn shared_offsets_and_order() {
        let s = Scene::parse(
            "stroke 10 0 1\npair 0 1 -2 0 3 4\npair 1 10 10 1 20 20\nput 2 100 100",
            &[],
            4,
        )
        .unwrap();
        let mut at = vec![];
        s.visit(|x, y, _| at.push((x, y)));
        assert_eq!(at, [(111, 108), (113, 114), (121, 118), (123, 124)]);
        assert_eq!((s.node_count(), s.leaves), (3, 4));
    }
    #[test]
    fn check_glyph_scale_before_drawing() {
        for size in [0, -1, 65536] {
            let input = format!("sized 0 0 {size}\nput 0 0 0");
            assert!(
                matches!(Scene::parse(&input,&[],1),Err(e) if e.ends_with("invalid glyph size"))
            );
        }
    }

    #[test]
    fn reject_invalid_references_and_expansion_before_visiting() {
        for bad in [
            "glyph 0 0",
            "pair 0 0 0 0 0 0",
            "put 0 0 0",
            "stroke 1 0 0",
            "stroke 1 0 1 extra",
        ] {
            assert!(Scene::parse(&format!("{bad}\nput 0 0 0"), &[], 4).is_err());
        }
        let mut s = String::from("stroke 1 0 1\n");
        for i in 0..80 {
            s.push_str(&format!("pair {i} 0 0 {i} 0 0\n"));
        }
        s.push_str("put 80 0 0");
        assert!(matches!(Scene::parse(&s,&[],1_000_000),Err(e) if e.contains("too many")));
    }
}
