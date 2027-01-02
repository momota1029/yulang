// Preserve every visit number, including holes. No replay result is written
// back into the source book. The visitor can only move forward.
pub(super) struct Log<T> {
    visits: usize,
    data: Vec<(usize, T)>,
}

impl<T> Log<T> {
    pub(super) fn new() -> Self {
        Self {
            visits: 0,
            data: Vec::new(),
        }
    }

    pub(super) fn record(&mut self, value: Option<T>) {
        if let Some(v) = value {
            self.data.push((self.visits, v));
        }
        self.visits += 1;
    }

    pub(super) fn seal(&mut self) {
        self.data.shrink_to_fit();
    }

    pub(super) fn len(&self) -> usize {
        self.visits
    }

    pub(super) fn capacity(&self) -> usize {
        self.data.capacity()
    }

    pub(super) fn items(&self) -> &[(usize, T)] {
        &self.data
    }

    pub(super) fn values_mut(&mut self) -> impl Iterator<Item = &mut T> {
        self.data.iter_mut().map(|(_, v)| v)
    }

    pub(super) fn lookup(&self, visit: usize, next: usize) -> Option<&T> {
        let (index, t) = self.data.get(next)?;
        (*index == visit).then_some(t)
    }
}
