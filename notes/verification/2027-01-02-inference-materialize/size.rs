// Append only in the storage audit. Count logical and physical lengths at
// destruction and buffer release, not allocation capacity or peak memory.
impl Values {
    fn report(&self) {
        if !self.is_empty() {
            eprintln!(
                "SLOTS {} {} {} {} {}",
                self.len(),
                self.dense.len(),
                self.offsets.len(),
                std::mem::size_of::<Port>(),
                std::mem::size_of::<usize>()
            );
        }
    }
}
impl Drop for Values {
    fn drop(&mut self) {
        self.report();
    }
}
