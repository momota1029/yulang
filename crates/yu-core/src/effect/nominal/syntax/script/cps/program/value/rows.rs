//! A rectangular text table is a non-mobile list of lists. Keep only
//! trimmed byte ranges until a row or a field is actually requested.
use super::*;
use crate::recursive::branch::primitive::columns::{Rectangle, rectangle};

pub(in super::super) struct Rows {
    text: Arc<str>,
    table: Rectangle,
}

impl V {
    pub(super) fn text_rows(&self, sep: &str) -> Run<Self> {
        let Value::Text(text) = self.clone().scalar()? else {
            return Err(Invalid);
        };
        let Some(table) = rectangle(&text, sep) else {
            return Ok(Self::Empty);
        };
        let rows = Rows { text, table };
        Ok(Self::List(0, Rc::new(Sequence::Rows(Rc::new(rows)))))
    }

    // RegisterCalls.view. The first visible row is the header. A short
    // data row leaves the original checked indexing to the caller.
    pub(super) fn project_column(&self, position: &V) -> Run<Self> {
        let Ok(j) = usize::try_from(position.integer()?) else {
            return Ok(Self::Empty);
        };
        let n = self.len()?;
        if n <= 1 {
            return Ok(Self::Empty);
        }
        let mut items = VecDeque::new();
        items.try_reserve_exact(n - 1).map_err(|_| Invalid)?;
        if let Self::List(start, data) = self
            && let Sequence::Rows(rows) = data.storage()
        {
            let width = rows.table.width;
            if j >= width {
                return Ok(Self::Empty);
            }
            for i in *start as usize + 1..data.len() {
                items.push_back(rows.field(i * width + j)?);
            }
        } else {
            for i in 1..n {
                let row = self.at(i)?;
                if j >= row.len()? {
                    return Ok(Self::Empty);
                }
                let field = row.at(j)?;
                field.text()?;
                items.push_back(field);
            }
        }
        Ok(Self::list(items, Elements::Plain))
    }
}

impl Rows {
    pub(super) fn len(&self) -> usize {
        self.table.cells.len() / self.table.width
    }

    // Materialize just the selected row so it can outlive a large table
    // without retaining the original input or the other rows' ranges.
    pub(super) fn row(&self, i: usize) -> Run<V> {
        if i >= self.len() {
            return Err(Invalid);
        }
        let start = i * self.table.width;
        let items = (start..start + self.table.width)
            .map(|k| self.field(k))
            .collect::<Run<_>>()?;
        Ok(V::list(items, Elements::Plain))
    }

    fn field(&self, k: usize) -> Run<V> {
        let range = self.table.cells.get(k).ok_or(Invalid)?;
        let field = self.text.get(range.clone()).ok_or(Invalid)?;
        Ok(V::pack(Value::Text(field.into())))
    }
}

#[test]
fn projection_skips_only_the_visible_header_and_releases_the_source() -> Run<()> {
    use crate::recursive::branch::primitive::Op;

    let source: Arc<str> = "x,y\nk,v\na,1\nb,2\nc,3".into();
    let weak = Arc::downgrade(&source);
    let table = V::native(
        Op::Rows,
        &[
            V::pack(Value::Text(source)),
            V::pack(Value::Text(",".into())),
        ],
    )?;
    let view = table.project(&Projection::Rest(1, 1))?;
    let row = view.at(1)?;
    let column = V::native(Op::Project, &[V::Small(1), view])?;
    drop(table);
    assert!(weak.upgrade().is_none());
    assert_eq!(row.at(0)?.text()?, "a");
    assert_eq!(column.len()?, 2);
    assert_eq!(column.at(0)?.text()?, "1");
    assert_eq!(column.at(1)?.text()?, "2");
    Ok(())
}

#[test]
fn ordinary_rows_keep_valid_columns_and_discard_a_short_row_prefix() -> Run<()> {
    let text = |s: &str| V::pack(Value::Text(s.into()));
    let row = |a, b| V::flat(VecDeque::from([text(a), text(b)]));
    let table = V::flat(VecDeque::from([
        row("k", "v"),
        row("a", "1"),
        V::single(text("b")),
    ]));
    let first = table.project_column(&V::Small(0))?;
    assert_eq!(first.len()?, 2);
    assert_eq!(first.at(1)?.text()?, "b");
    assert_eq!(table.project_column(&V::Small(1))?.len()?, 0);
    Ok(())
}
