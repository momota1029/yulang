//! An immutable text list indexed by validated UTF-8 ranges. Slicing
//! and column projection change only the visible span and stride.
use super::{List, Node, OnceCell, Rc, Value};
use std::{ops::Range, sync::Arc};

// The table reader chooses one offset width for the entire input.
// Narrow offsets are promoted only when a field is read.
pub(crate) enum FieldRanges {
    // Includes zero and a sentinel just past the final delimiter
    // (real or virtual). Each adjacent pair describes one field.
    Delimited(Vec<u32>),
    Compact(Vec<Range<u32>>),
    Wide(Vec<Range<usize>>),
}

impl FieldRanges {
    pub(crate) fn len(&self) -> usize {
        match self {
            Self::Delimited(v) => v.len() - 1,
            Self::Compact(v) => v.len(),
            Self::Wide(v) => v.len(),
        }
    }

    #[inline]
    pub(crate) fn get(&self, i: usize) -> Option<Range<usize>> {
        match self {
            Self::Delimited(v) => {
                let &[start, next] = v.get(i..)?.first_chunk()?;
                Some(start as usize..(next - 1) as usize)
            }
            Self::Compact(v) => v.get(i).map(|r| r.start as usize..r.end as usize),
            Self::Wide(v) => v.get(i).cloned(),
        }
    }
}

struct Packed {
    text: Arc<str>,
    cells: FieldRanges,
}

impl Packed {
    // The caller already bounded all decimal words and the header in bytes.
    fn arguments(args: &[String], metrics: &[i32], bytes: usize) -> Self {
        let len = args.len() + metrics.len();
        let mut text = String::with_capacity(bytes);
        let mut ranges = Vec::with_capacity(len);
        for s in args {
            let start = text.len() as u32;
            text.push_str(s);
            ranges.push(start..text.len() as u32);
        }
        let mut buffer = itoa::Buffer::new();
        for &n in metrics {
            let start = text.len() as u32;
            text.push_str(buffer.format(n));
            ranges.push(start..text.len() as u32);
        }
        Self {
            text: text.into(),
            cells: FieldRanges::Compact(ranges),
        }
    }
}

enum Source {
    Text(Packed),
    Printed {
        header: Vec<String>,
        metrics: Vec<i32>,
        bytes: usize,
        text: OnceCell<Packed>,
    },
}

impl Source {
    // Most consumers inspect only the header before reading all the
    // remaining fields as decimal integers. Share formatting on demand
    // between arbitrary text windows of the same immutable reply.
    fn packed(&self) -> &Packed {
        match self {
            Self::Text(text) => text,
            Self::Printed {
                header,
                metrics,
                bytes,
                text,
            } => text.get_or_init(|| Packed::arguments(header, metrics, *bytes)),
        }
    }
}

pub(super) struct Fields {
    source: Rc<Source>,
    // Only the original widths are known uniform. A weak reference
    // preserves their identity without keeping the data alive.
    widths: std::rc::Weak<Node>,
    start: usize,
    stride: usize,
    pub(super) len: usize,
    flat: OnceCell<Box<[Value]>>,
}

impl Fields {
    pub(super) fn get(&self, i: usize) -> Option<&str> {
        if i >= self.len {
            return None;
        }
        let index = self.start + i * self.stride;
        if let Source::Printed { header, .. } = self.source.as_ref()
            && let Some(s) = header.get(index)
        {
            return Some(s);
        }
        let packed = self.source.packed();
        packed.text.get(packed.cells.get(index)?)
    }

    pub(super) fn values(&self) -> &[Value] {
        self.flat
            .get_or_init(|| self.iter().map(|s| Value::Text(s.into())).collect())
    }

    fn spans(&self) -> impl ExactSizeIterator<Item = Range<usize>> {
        let cells = &self.source.packed().cells;
        (0..self.len).map(move |i| {
            cells
                .get(self.start + i * self.stride)
                .expect("validated field range")
        })
    }

    fn iter(&self) -> impl ExactSizeIterator<Item = &str> {
        let text = &self.source.packed().text;
        self.spans().map(move |span| &text[span])
    }

    // Both callers select a nonempty subsequence of this visible list.
    pub(super) fn window(&self, first: usize, step: usize, len: usize) -> List {
        debug_assert!(step > 0 && len > 0 && first + (len - 1) * step < self.len);
        List(Some(Rc::new(Node::Fields(Box::new(Self {
            source: self.source.clone(),
            widths: std::rc::Weak::new(),
            start: self.start + first * self.stride,
            stride: if len == 1 { 1 } else { self.stride * step },
            len,
            flat: OnceCell::new(),
        })))))
    }
}

#[cfg(feature = "syntax")]
impl List {
    // An argument may contain any separator and may be empty. Record
    // validated byte endpoints, never split the concatenation again.
    pub(in super::super) fn arguments(args: &[String], metrics: &[i32]) -> Option<Self> {
        let len = args.len().checked_add(metrics.len())?;
        if len == 0 {
            return Some(Self::default());
        }
        let bytes = args
            .iter()
            .try_fold(0usize, |n, s| n.checked_add(s.len()))?;
        // A signed i32 needs at most 11 decimal bytes including its sign.
        let bytes = bytes.checked_add(metrics.len().checked_mul(11)?)?;
        // The temporary string must fit within the per-value storage
        // saved by the indices, even if every argument is different.
        let saved = size_of::<Value>() - size_of::<Range<u32>>();
        if bytes > len.saturating_mul(saved) || u32::try_from(bytes).is_err() {
            return None;
        }
        let source = if metrics.is_empty() || args.len() > 4096 {
            Source::Text(Packed::arguments(args, metrics, bytes))
        } else {
            Source::Printed {
                header: args.to_vec(),
                metrics: metrics.to_vec(),
                bytes,
                text: OnceCell::new(),
            }
        };
        let fields = Fields {
            source: Rc::new(source),
            widths: std::rc::Weak::new(),
            start: 0,
            stride: 1,
            len,
            flat: OnceCell::new(),
        };
        Some(Self(Some(Rc::new(Node::Fields(Box::new(fields))))))
    }

    // The full-width decimal parser agrees with printing every i32.
    // A mixed, replaced, concatenated or strided view must read the text.
    pub(in super::super) fn printed_words(&self) -> Option<Self> {
        let Node::Fields(fields) = self.0.as_deref()? else {
            return None;
        };
        let Source::Printed {
            header, metrics, ..
        } = fields.source.as_ref()
        else {
            return None;
        };
        if fields.stride != 1 {
            return None;
        }
        let start = fields.start.checked_sub(header.len())?;
        let visible = metrics.get(start..)?.get(..fields.len)?;
        Some(Self::ints(visible.iter().map(|&n| i64::from(n)).collect()))
    }

    pub(in super::super) fn table(text: &Arc<str>, sep: &str) -> Option<(Self, Self)> {
        let data = super::super::primitive::columns::rectangle(text, sep)?;
        let len = data.cells.len();
        let widths = Self::ints(vec![i64::try_from(data.width).ok()?; len / data.width]);
        let cells = Fields {
            source: Rc::new(Source::Text(Packed {
                text: text.clone(),
                cells: data.cells,
            })),
            widths: Rc::downgrade(widths.0.as_ref()?),
            start: 0,
            stride: 1,
            len,
            flat: OnceCell::new(),
        };
        Some((widths, Self(Some(Rc::new(Node::Fields(Box::new(cells)))))))
    }

    // NestedColumns.boundaries: verify the current widths, including
    // after a slice or replacement. Other tables keep checked indexing.
    pub(in super::super) fn project(&self, sizes: &List, pos: usize) -> Option<Self> {
        let Node::Fields(fields) = self.0.as_deref()? else {
            return None;
        };
        let sizes = sizes.0.as_ref()?;
        let Node::Ints(super::Words::Stored(rows)) = sizes.as_ref() else {
            return None;
        };
        let width = usize::try_from(*rows.first()?).ok()?;
        if rows.len() < 2
            || pos >= width
            || rows.len().checked_mul(width)? != fields.len
            || (fields.widths.as_ptr() != Rc::as_ptr(sizes) && rows.iter().any(|n| *n != rows[0]))
        {
            return None;
        }
        Some(fields.window(width + pos, width, rows.len() - 1))
    }

    // Limit the offsets to the first and last visible boundary pairs
    // once, so plain columns need no range-format dispatch per field.
    pub(in super::super) fn delimited_spans(
        &self,
    ) -> Option<(&str, impl ExactSizeIterator<Item = Range<usize>> + Clone)> {
        let Node::Fields(fields) = self.0.as_deref()? else {
            return None;
        };
        let Source::Text(Packed {
            text,
            cells: FieldRanges::Delimited(offsets),
        }) = fields.source.as_ref()
        else {
            return None;
        };
        let stride = fields.stride;
        let last = fields.len.checked_sub(1)?.checked_mul(stride)?;
        let starts = offsets.get(fields.start..)?.get(..last.checked_add(2)?)?;
        let spans = (0..fields.len).map(move |i| {
            let &[start, next] = starts[i * stride..]
                .first_chunk()
                .expect("validated boundary pair");
            start as usize..(next - 1) as usize
        });
        Some((text.as_ref(), spans))
    }

    // Keep the whole backing slice available for bounded word reads
    // while projecting only the spans visible in this window.
    pub(in super::super) fn field_spans(
        &self,
    ) -> Option<(&str, impl ExactSizeIterator<Item = Range<usize>>)> {
        let Node::Fields(fields) = self.0.as_deref()? else {
            return None;
        };
        Some((fields.source.packed().text.as_ref(), fields.spans()))
    }

    pub(in super::super) fn fields(&self) -> Option<impl ExactSizeIterator<Item = &str>> {
        let Node::Fields(fields) = self.0.as_deref()? else {
            return None;
        };
        Some(fields.iter())
    }
}

#[cfg(all(test, feature = "syntax"))]
mod tests {
    use super::super::{Exit, Instruction, Op, RowWindow, Slot, Walks, Words};
    use super::*;

    fn lazy(xs: &List) -> &Fields {
        let Some(Node::Fields(fields)) = xs.0.as_deref() else {
            panic!("expected a text view")
        };
        assert!(fields.flat.get().is_none());
        fields
    }

    #[test]
    fn only_contiguous_metric_windows_skip_parsing() {
        let metrics = [i32::MIN, -1, 0, i32::MAX];
        let header = ["1".into(), "2".into()];
        let args = List::arguments(&header, &metrics).unwrap();
        assert_eq!(lazy(&args).get(1), Some("2"));
        assert!(args.printed_words().is_none());
        assert!(args.trim(1, 0).unwrap().printed_words().is_none());

        let visible = args.trim(2, 0).unwrap().trim(1, 1).unwrap();
        assert_eq!(
            visible.printed_words().unwrap().slice(),
            &[Value::Num((-1).into()), Value::Num(0.into())],
        );
        let strided = lazy(&args).window(2, 2, 2);
        assert!(strided.printed_words().is_none());
        assert!(strided.fields().unwrap().eq(["-2147483648", "0"]));
        assert_eq!(lazy(&args).get(5), Some("2147483647"));
        assert!(
            args.fields()
                .unwrap()
                .eq(["1", "2", "-2147483648", "-1", "0", "2147483647"])
        );
        assert!(visible.fields().unwrap().eq(["-1", "0"]));
    }

    #[test]
    fn reading_large_decimal_columns_keeps_both_text_windows_borrowed() {
        use super::super::super::{
            choices::Choices,
            primitive::{Call, Memo, Op, TextState},
        };
        let metrics: Vec<_> = (-2048..=2048).collect();
        let args = List::arguments(&["--flow".into(), "✴".into()], &metrics).unwrap();
        let fields = args.trim(2, 0).unwrap();
        let call = Call {
            op: Op::Decimals,
            args: [0; 3],
            result: 1,
        };
        let mut memo = Memo::default();
        let mut state = TextState::default();
        let mut cells = [Slot::List(fields.clone()), Slot::scalar(Value::Bit(false))];
        for _ in 0..2 {
            assert!(matches!(
                call.execute(
                    &mut cells,
                    &mut Choices::default(),
                    Some(&mut memo),
                    &mut state
                ),
                Some(Ok(()))
            ));
            let Slot::List(values) = &cells[1] else {
                panic!("expected a number list")
            };
            assert!(
                values.slice().iter().eq(metrics
                    .iter()
                    .map(|n| Value::Num((*n).into()))
                    .collect::<Vec<_>>()
                    .iter())
            );
            let Source::Printed { text, .. } = lazy(&args).source.as_ref() else {
                panic!()
            };
            assert!(text.get().is_none());
            lazy(&fields);
        }
        assert_eq!(memo.decimal_hits, 0);
    }

    #[test]
    fn reading_a_header_and_projecting_a_strided_column_keep_cells_borrowed() {
        let (sizes, items) = List::table(&"a,b\nX,-0\nY,NA\nZ,001.0\n".into(), ",").unwrap();
        let cells = [
            Slot::List(sizes.clone()),
            Slot::List(items.clone()),
            Slot::scalar(Value::Num(0.into())),
        ];
        let header = Instruction {
            op: Op::Segment {
                lengths: smallvec::smallvec![0],
                values: 1,
                window: RowWindow::Item(2),
            },
            to: 3,
            cast: None,
        };
        let mut walks = Walks::default();
        let Some(Exit::Return(Slot::List(header))) = header.execute(&cells, &mut walks, None)
        else {
            panic!("expected header")
        };
        let column = items.project(&sizes, 1).unwrap();
        assert_eq!(header.fields().unwrap().collect::<Vec<_>>(), ["a", "b"]);
        assert_eq!(
            column.fields().unwrap().collect::<Vec<_>>(),
            ["-0", "NA", "001.0"]
        );
        let middle = column.trim(1, 1).unwrap();
        assert_eq!(walks.read(0, &middle, 0), Some(Value::Text("NA".into())));
        for xs in [&header, &column, &middle] {
            assert!(Rc::ptr_eq(&lazy(xs).source, &lazy(&items).source));
        }
        let Some(Node::Ints(Words::Stored(widths))) = sizes.0.as_deref() else {
            panic!()
        };
        assert!(!widths.expanded());
        let (text, spans) = middle.field_spans().unwrap();
        assert_eq!(spans.map(|s| &text[s]).collect::<Vec<_>>(), ["NA"]);
        assert_eq!(middle.slice(), [Value::Text("NA".into())]);
        lazy(&items);
        lazy(&column);
    }

    #[test]
    fn shared_boundary_pairs_respect_strides_slices_and_final_empty_fields() {
        for end in ["", "\n"] {
            let text: Arc<str> =
                format!("a,b,c\n{}d,-0,{end}", "x,12,\ny,3,4\n".repeat(400)).into();
            let (sizes, items) = List::table(&text, ",").unwrap();
            for pos in 0..3 {
                let col = items.project(&sizes, pos).unwrap();
                for xs in [
                    col.clone(),
                    col.trim(2, 3).unwrap(),
                    col.trim(800, 0).unwrap(),
                ] {
                    let (backing, spans) = xs.delimited_spans().unwrap();
                    assert_eq!(spans.len(), xs.len());
                    assert!(spans.clone().eq(xs.field_spans().unwrap().1));
                    assert!(spans.map(|r| &backing[r]).eq(xs.fields().unwrap()));
                    lazy(&xs);
                }
            }
        }
        let (_, compact) = List::table(&"a,b\nx,y\n".into(), ",").unwrap();
        assert!(compact.delimited_spans().is_none());
    }

    #[test]
    fn only_the_current_visible_widths_authorize_strided_reads() {
        let (sizes, cells) = List::table(&"a,b\nx,y\n0,1\n2,3\n4,5".into(), ",").unwrap();
        assert_eq!(
            lazy(&cells).widths.as_ptr(),
            Rc::as_ptr(sizes.0.as_ref().unwrap())
        );
        let other = List::ints(vec![2, 2, 2, 1, 3]);
        assert!(cells.project(&other, 1).is_none());
        let body = cells.trim(2, 2).unwrap();
        assert!(lazy(&body).widths.upgrade().is_none());
        let widths = sizes.trim(1, 1).unwrap();
        assert!(body.project(&sizes, 0).is_none());
        assert!(body.project(&widths, 2).is_none());
        assert!(body.project(&List::ints(vec![2, 1, 3]), 0).is_none());
        let ys = body.project(&widths, 1).unwrap();
        let changed = ys.replace(1, &Value::Text("9".into())).unwrap();
        assert_eq!(ys.slice(), ["1", "3"].map(|s| Value::Text(s.into())));
        assert_eq!(changed.slice(), ["1", "9"].map(|s| Value::Text(s.into())));
        lazy(&cells);
    }
}
