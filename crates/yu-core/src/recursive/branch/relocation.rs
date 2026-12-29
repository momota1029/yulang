//! Verified straight-line bodies. Each view points directly into a bounded
//! allocation, never into a previous revision or its page table.
use super::{Executable, Image, Instruction as I, Op, Value, image::Body};
use std::sync::{Arc, OnceLock};

pub(crate) struct Span {
    pub start: usize,
    pub previous: usize,
    pub len: usize,
}

const PAGE: usize = 64;

#[derive(Debug)]
struct Row {
    body: Arc<Body>,
    // None excludes non-appends. Only constructed from checked code.
    back: Option<usize>,
}

impl Row {
    fn read(slot: usize, body: Arc<Body>) -> Self {
        let distance = |op: &I| match op {
            I::Push(Value::Text(_)) => Some(0),
            I::Capture(i) if *i < slot => Some(slot - i),
            _ => None,
        };
        let back = match body.code.as_slice() {
            [l, r, I::Op(Op::Append), I::Return] => {
                distance(l).zip(distance(r)).map(|(l, r)| l.max(r))
            }
            _ => None,
        };
        Self { body, back }
    }
}

#[derive(Debug)]
struct Page {
    rows: Arc<Vec<Row>>,
    offset: usize,
    start: usize,
    end: usize,
    bias: isize,
    need: Option<usize>,
}

impl Page {
    fn rows(&self) -> &[Row] {
        &self.rows[self.offset..][..self.end - self.start]
    }

    // InlineTree.Code.need_append. When cutting a page, a load may
    // reach into the omitted prefix even if the entire page was closed.
    fn required(&self, skip: usize, len: usize) -> Option<usize> {
        if skip == 0 && len == self.end - self.start {
            return self.need;
        }
        self.rows()[skip..][..len]
            .iter()
            .enumerate()
            .try_fold(0, |n, (j, row)| Some(n.max(row.back?.saturating_sub(j))))
    }
}

#[derive(Debug, Default)]
pub(super) struct Pages {
    parts: Vec<Page>,
}

impl Pages {
    pub(super) fn len(&self) -> usize {
        self.parts.last().map_or(0, |p| p.end)
    }

    pub(super) fn push(&mut self, body: Arc<Body>) {
        let start = self.len();
        let row = Row::read(start.saturating_sub(1), body);
        if let Some(p) = self.parts.last_mut()
            && p.bias == 0
            && p.offset == 0
            && p.rows.len() == start - p.start
            && p.rows.len() < PAGE
            && let Some(rows) = Arc::get_mut(&mut p.rows)
        {
            p.need = p
                .need
                .zip(row.back)
                .map(|(a, b)| a.max(b.saturating_sub(rows.len())));
            rows.push(row);
            p.end += 1;
            return;
        }
        self.parts.push(Page {
            offset: 0,
            start,
            end: start + 1,
            bias: 0,
            need: row.back,
            rows: Arc::new(vec![row]),
        });
    }

    pub(super) fn appends(&self, start: usize, end: usize) -> bool {
        // Whole pages containing only checked appends have scalar text
        // entries. A cut may exclude non-appends on either side.
        self.parts[self.locate(start)..]
            .iter()
            .take_while(|p| p.start < end)
            .all(|p| {
                let first = p.start.max(start);
                p.required(first - p.start, p.end.min(end) - first)
                    .is_some()
            })
    }

    fn locate(&self, i: usize) -> usize {
        self.parts.partition_point(|p| p.end <= i)
    }

    pub(super) fn get(&self, i: usize) -> Option<(&Arc<Body>, isize)> {
        let p = self.parts.get(self.locate(i))?;
        Some((&p.rows()[i - p.start].body, p.bias))
    }

    // The caller discards the whole builder on failure. Distances stay
    // unchanged across moves, even if two pages have different biases.
    pub(super) fn splice(&mut self, old: &Self, from: usize, len: usize) -> Option<usize> {
        let stop = from.checked_add(len)?;
        if stop > old.len() {
            return None;
        }
        let delta = isize::try_from(self.len())
            .ok()?
            .checked_sub(isize::try_from(from).ok()?)?;
        let mut shifted = 0;
        for p in &old.parts[old.locate(from)..] {
            if p.start >= stop {
                break;
            }
            let first = p.start.max(from);
            let skip = first - p.start;
            let count = p.end.min(stop) - first;
            let need = p.required(skip, count)?;
            if need > first - from {
                return None;
            }
            let start = self.len();
            let bias = p.bias.checked_add(delta)?;
            if bias != 0 {
                shifted += count;
            }
            self.parts.push(Page {
                rows: p.rows.clone(),
                offset: p.offset + skip,
                start,
                end: start.checked_add(count)?,
                bias,
                need: Some(need),
            });
        }
        Some(shifted)
    }
}

#[derive(Debug)]
pub(super) struct Map {
    pub pages: Arc<Pages>,
    absolute: OnceLock<Executable>,
}

impl Map {
    pub(super) fn new(pages: Arc<Pages>) -> Box<Self> {
        Box::new(Self {
            pages,
            absolute: OnceLock::new(),
        })
    }

    // Cursor is local to each validation or execution, including nested
    // runs. Sequential traversal normally stays on this or the next page.
    pub(super) fn lookup(
        &self,
        i: usize,
        cursor: &std::cell::Cell<usize>,
    ) -> Option<(&Body, isize)> {
        let mut k = cursor.get();
        let mut p = self.pages.parts.get(k)?;
        if i == p.end {
            k += 1;
            p = self.pages.parts.get(k)?;
        } else if i < p.start || i > p.end {
            k = self.pages.locate(i);
            p = self.pages.parts.get(k)?;
        }
        cursor.set(k);
        Some((&p.rows()[i - p.start].body, p.bias))
    }

    pub(super) fn export(&self) -> &Executable {
        self.absolute.get_or_init(|| materialize(&self.pages))
    }

    pub(super) fn into_export(self) -> Executable {
        self.absolute
            .into_inner()
            .unwrap_or_else(|| materialize(&self.pages))
    }
}

// Only consumers of the portable image pay for absolute operands.
fn materialize(pages: &Pages) -> Executable {
    let mut bodies = Vec::with_capacity(pages.len());
    for p in &pages.parts {
        for row in p.rows() {
            let body = &row.body;
            if p.bias == 0 {
                bodies.push(body.clone());
                continue;
            }
            let code = body
                .code
                .iter()
                .map(|op| match op {
                    I::Push(v) => I::Push(v.clone()),
                    I::Capture(n) => I::Capture(n.checked_add_signed(p.bias).expect("local read")),
                    I::Op(Op::Append) => I::Op(Op::Append),
                    I::Return => I::Return,
                    _ => unreachable!("only string appends can be relocated"),
                })
                .collect();
            let entries = body
                .entries
                .each_ref()
                .map(|entry| entry.as_ref().map(|e| e.mask().entry(Vec::new())))
                .into();
            bodies.push(Arc::new(Body { code, entries }));
        }
    }
    Image {
        initializers: bodies.len() - 1,
        bodies: bodies.into(),
        layouts: Default::default(),
    }
    .link()
    .expect("closed initializer relocation")
}
#[test]
fn summarizing_a_cut_preserves_cross_page_dependencies() {
    use std::cell::Cell;
    let append = |i| {
        Arc::new(Body {
            code: vec![
                i,
                I::Push(Value::Text("y".into())),
                I::Op(Op::Append),
                I::Return,
            ],
            entries: std::array::from_fn(|_| None).into(),
        })
    };
    let mut original = Pages::default();
    for i in 0..PAGE * 3 {
        // Body 0 is reserved. A load in page 2 reaches back into page 1.
        original.push(append(if i == PAGE * 2 - 1 {
            I::Capture(2)
        } else {
            I::Push(Value::Text("x".into()))
        }));
    }
    assert_eq!(original.parts.len(), 3);
    let end = PAGE * 2 + 5;
    assert!(Pages::default().splice(&original, 4, end - 4).is_none());
    assert!(Pages::default().splice(&original, PAGE, PAGE - 1).is_some());
    let mut next = Pages::default();
    assert_eq!(next.splice(&original, 3, end - 3), Some(end - 3));
    assert_eq!(next.parts.len(), 3);
    for (a, b) in original.parts.iter().zip(&next.parts) {
        assert!(Arc::ptr_eq(&a.rows, &b.rows));
    }
    // Moving the view cannot turn a dangling read into a local one.
    assert!(Pages::default().splice(&next, 1, end - 4).is_none());
    let map = Map::new(Arc::new(next));
    let cursor = Cell::new(0);
    for i in [0, PAGE - 4, PAGE - 3, end - 4, 0, end - 4, PAGE] {
        let (b, bias) = map.lookup(i, &cursor).unwrap();
        assert_eq!(bias, -3);
        assert!(std::ptr::eq(b, original.get(i + 3).unwrap().0.as_ref()));
    }
    assert!(map.lookup(end - 3, &cursor).is_none());
}
