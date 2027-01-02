// The index in this vector is the preorder number. Write only between checks.
use std::cell::RefCell;
use std::time::Instant;

struct Event {
    tag: u8,
    stop: usize,
    ns: u64,
}
thread_local! {
    static LOG: RefCell<Vec<Event>> = const { RefCell::new(Vec::new()) };
}
pub struct Timer(usize, Instant);
pub fn enter(tag: u8) -> Timer {
    let i = LOG.with_borrow_mut(|v| {
        let i = v.len();
        v.push(Event {
            tag,
            stop: 0,
            ns: 0,
        });
        i
    });
    Timer(i, Instant::now())
}
impl Drop for Timer {
    fn drop(&mut self) {
        let ns = self.1.elapsed().as_nanos() as u64;
        LOG.with_borrow_mut(|v| {
            v[self.0].stop = v.len();
            v[self.0].ns = ns;
        });
    }
}
pub fn clear() {
    LOG.with_borrow_mut(|v| {
        v.clear();
        v.reserve(150000);
    });
}
pub fn report() {
    use std::io::{BufWriter, Write};
    let mut out = BufWriter::new(std::io::stdout().lock());
    LOG.with_borrow(|v| {
        for e in v {
            writeln!(out, "{} {} {}", e.tag as char, e.stop, e.ns).unwrap();
        }
    });
}
