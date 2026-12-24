//! Kind equations are independent of subtyping and value flow. Solve
//! them by unification with an occurs check before allowing a projection.
use super::*;

pub(super) type Id = usize;
pub(super) const VALUE: Id = 0;
pub(super) const ROW: Id = 1;

#[derive(Clone, Copy)]
enum Cell {
    Value,
    Row,
    Arrow(Id, Id),
    Link(Id),
    Free,
}

// Store solved declaration kinds without references to syntax trees.
// A fresh implementation can add variables but cannot change a declaration.
pub(super) struct Closed(Vec<Cell>);

impl Closed {
    pub(super) fn open(&self) -> Solver {
        Solver {
            cells: self.0.clone(),
            origin: HashMap::new(),
        }
    }
}

pub(super) struct Solver {
    cells: Vec<Cell>,
    origin: HashMap<Id, Node>,
}

impl Default for Solver {
    fn default() -> Self {
        Self {
            cells: vec![Cell::Value, Cell::Row],
            origin: HashMap::new(),
        }
    }
}

impl Solver {
    pub(super) fn snapshot(&self) -> Closed {
        Closed(self.cells.clone())
    }
    fn push(&mut self, cell: Cell) -> Id {
        let i = self.cells.len();
        self.cells.push(cell);
        i
    }

    pub(super) fn fresh(&mut self, site: &Node) -> Id {
        let id = self.push(Cell::Free);
        self.origin.insert(id, site.clone());
        id
    }

    pub(super) fn arrow(&mut self, arg: Id, out: Id) -> Id {
        self.push(Cell::Arrow(arg, out))
    }

    pub(super) fn function(&mut self, params: &[Id]) -> Id {
        params
            .iter()
            .rev()
            .fold(VALUE, |out, &arg| self.arrow(arg, out))
    }

    fn root(&self, mut v: Id) -> Id {
        while let Cell::Link(i) = self.cells[v] {
            v = i;
        }
        v
    }

    fn contains(&self, a: Id, needle: Id) -> bool {
        let mut stack = vec![a];
        let mut seen = std::collections::HashSet::new();
        while let Some(i) = stack.pop() {
            let id = self.root(i);
            if id == needle {
                return true;
            }
            if let Cell::Arrow(x, y) = self.cells[id]
                && seen.insert(id)
            {
                stack.extend([x, y]);
            }
        }
        false
    }

    fn display(&self, a: Id, budget: &mut usize) -> String {
        if *budget == 0 {
            return "…".into();
        }
        *budget -= 1;
        match self.cells[self.root(a)] {
            Cell::Value => "Type".into(),
            Cell::Row => "Row".into(),
            Cell::Free => "_".into(),
            Cell::Arrow(x, y) => format!(
                "({} -> {})",
                self.display(x, budget),
                self.display(y, budget)
            ),
            Cell::Link(_) => unreachable!(),
        }
    }

    pub(super) fn complete(&mut self, id: Id) {
        let mut pending = vec![id];
        let mut seen = std::collections::HashSet::new();
        while let Some(i) = pending.pop() {
            let i = self.root(i);
            if !seen.insert(i) {
                continue;
            }
            match self.cells[i] {
                Cell::Free => self.cells[i] = Cell::Link(VALUE),
                Cell::Arrow(domain, result) => pending.extend([domain, result]),
                _ => (),
            }
        }
    }

    pub(super) fn higher(&self, id: Id) -> bool {
        matches!(self.cells[self.root(id)], Cell::Arrow(..))
    }

    pub(super) fn unify(&mut self, expected: Id, actual: Id, site: &Node) -> Check<()> {
        let mut todo = vec![(expected, actual)];
        let mut seen = std::collections::HashSet::new();
        while let Some((l, r)) = todo.pop() {
            let a = self.root(l);
            let b = self.root(r);
            if a == b || !seen.insert((a, b)) {
                continue;
            }
            let infinite = match (self.cells[a], self.cells[b]) {
                (Cell::Arrow(i, j), Cell::Arrow(k, m)) => {
                    todo.extend([(j, m), (i, k)]);
                    continue;
                }
                (Cell::Free, _) | (_, Cell::Free) => {
                    let (v, t) = if matches!(self.cells[a], Cell::Free) {
                        (a, b)
                    } else {
                        (b, a)
                    };
                    if !self.contains(t, v) {
                        self.cells[v] = Cell::Link(t);
                        continue;
                    }
                    true
                }
                _ => false,
            };
            let earlier = [actual, expected, l, r]
                .into_iter()
                .filter_map(|i| self.origin.get(&i))
                .min_by_key(|n| n.text_range().start())
                .unwrap_or(site)
                .text_range();
            return Err(error(
                site,
                Cause::InconsistentKinds {
                    expected: self.display(expected, &mut 32).into(),
                    actual: if infinite {
                        "infinite kind".into()
                    } else {
                        self.display(actual, &mut 32).into()
                    },
                    first: earlier.start().into()..earlier.end().into(),
                },
            ));
        }
        Ok(())
    }
}
