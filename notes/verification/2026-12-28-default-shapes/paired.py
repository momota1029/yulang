"""Instrument a disposable checkout with the solver change applied for a paired, in-process comparison."""
from pathlib import Path
from subprocess import check_output

src = Path('crates/yu-core/src')
root = src / 'effect/nominal/syntax/script'
lib = src / 'lib.rs'
with lib.open('a') as f:
    f.write('''
pub mod paired {
    use std::cell::Cell;
    use std::time::Instant;
    thread_local! {
        pub static AFTER: Cell<bool> = const { Cell::new(false) };
        pub static DRIVER: Cell<(usize, u128)> = const { Cell::new((0, 0)) };
        pub static DEFAULTS: Cell<(usize, u128)> = const { Cell::new((0, 0)) };
        static ACTIVE: Cell<bool> = const { Cell::new(false) };
    }

    pub struct Driver(Instant);

    pub fn start() -> Option<Driver> {
        (!ACTIVE.replace(true)).then(|| Driver(Instant::now()))
    }

    impl Drop for Driver {
        fn drop(&mut self) {
            let ns = self.0.elapsed().as_nanos();
            let (n, total) = DRIVER.get();
            DRIVER.set((n + 1, total + ns));
            ACTIVE.set(false);
        }
    }
}
''')

rows = root / 'rows.rs'
s = rows.read_text()
i = s.index('        if group.is_empty() {', s.index('    fn solve_with('))
rows.write_text(s[:i] + '        let _timer = crate::paired::start();\n' + s[i:])

p = root / 'rows/defaults.rs'
baseline = check_output(['git', 'show', f'2c59a7e726:{p}'], text=True)
s = p.read_text()
marker = '    fn solve_defaults(&mut self) -> Option<bool> {'
assert s.count(marker) == baseline.count(marker) == 1
assert s.split(marker)[0] == baseline.split(marker)[0]
p.write_text(s.split(marker)[0] + marker + '''
        use crate::paired::{AFTER, DEFAULTS};
        let begin = std::time::Instant::now();
        let result = if AFTER.get() { self.after() } else { self.before() };
        let ns = begin.elapsed().as_nanos();
        let (n, total) = DEFAULTS.get();
        DEFAULTS.set((n + 1, total + ns));
        result
    }

    #[inline(never)]
    fn before(&mut self) -> Option<bool> {''' + baseline.split(marker)[1].rstrip()[:-1] + '''
    #[inline(never)]
    fn after(&mut self) -> Option<bool> {''' + s.split(marker)[1])
