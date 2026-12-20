//! §3 and §4b. Trims share storage. Only consumers that require
//! borrowed Values force a view, cached for this slice alone.
use super::{OnceCell, Rc, Value};
use std::ops::{Deref, Range};

pub(super) struct Packed<T> {
    data: Rc<Vec<T>>,
    range: Range<usize>,
    values: OnceCell<Box<[Value]>>,
}

impl<T> Deref for Packed<T> {
    type Target = [T];
    fn deref(&self) -> &Self::Target {
        &self.data[self.range.clone()]
    }
}

impl<T> Packed<T> {
    pub(super) fn new(data: Vec<T>) -> Self {
        Self {
            range: 0..data.len(),
            data: Rc::new(data),
            values: OnceCell::new(),
        }
    }

    pub(super) fn part(&self, range: Range<usize>) -> Self {
        let base = self.range.start;
        Self {
            data: self.data.clone(),
            range: base + range.start..base + range.end,
            values: OnceCell::new(),
        }
    }

    #[cfg(test)]
    pub(super) fn shares(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.data, &other.data)
    }

    #[cfg(test)]
    pub(super) fn expanded(&self) -> bool {
        self.values.get().is_some()
    }
}

impl Packed<f64> {
    pub(super) fn view(&self) -> &[Value] {
        self.values
            .get_or_init(|| self.iter().copied().map(Value::float).collect())
    }
}

impl Packed<i64> {
    // Only replace a whole, equally long, unshared allocation. A trim
    // can share the data even after its parent node becomes unique.
    pub(super) fn refill(&mut self, a: i64, b: i64) -> bool {
        if self.range != (0..self.data.len())
            || i128::from(b) - i128::from(a) + 1 != self.data.len() as i128
        {
            return false;
        }
        let Some(data) = Rc::get_mut(&mut self.data) else {
            return false;
        };
        self.values.take();
        data.clear();
        data.extend(a..=b);
        true
    }

    pub(super) fn view(&self) -> &[Value] {
        self.values
            .get_or_init(|| self.iter().map(|&x| Value::Num(x.into())).collect())
    }
}
