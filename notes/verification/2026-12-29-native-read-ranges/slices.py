"""Construct the alternative that compiles a second time after a change of input."""
from pathlib import Path
import sys

path = Path("crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/stateful")
p = Path(sys.argv[1]) / path / "native.rs"
s = p.read_text()
s = s.replace('#[derive(Default)]\npub(super) struct Site', '''#[derive(Clone, Copy, PartialEq, Eq)]
enum Readers {
    Slices,
    SlicesOrRanges,
}

#[derive(Default)]
pub(super) struct Site''').replace('    attempted: bool,', '    attempted: Option<Readers>,')
a = s.index('        // An open interval')
b = s.index('        let mut start = 0;',a)
s = s[:a]+'''        // An open interval often ends at the first item. Charge only
        // completed work. Emit plain loads until a read-only range
        // appears, then upgrade once. Retain no addresses or origins.
        const THRESHOLD: usize = 32_768;
        if self.attempted != Some(Readers::SlicesOrRanges)
            && (self.seen >= THRESHOLD || (window.finite && window.len >= THRESHOLD))
        {
            let readers = if memory.iter().any(|c| matches!(c, memory::Column::Range { owner: None, .. })) {
                Readers::SlicesOrRanges
            } else {
                Readers::Slices
            };
            if self.attempted != Some(readers) {
                if let Some(code) = Executable::new::<TRACE>(plan, readers) {
                    self.attempted = Some(readers);
                    self.compiled = Some(code);
                } else {
                    // Stop trying. Any earlier entry still rejects ranges.
                    self.attempted = Some(Readers::SlicesOrRanges);
                }
            }
        }
'''+s[b:]
s = s.replace('fn new<const TRACE: bool>(plan: &Plan) -> Option<Self>', 'fn new<const TRACE: bool>(plan: &Plan, readers: Readers) -> Option<Self>').replace('(false, Kind::Int) => Access::ReadInt,', '(false, Kind::Int) if readers == Readers::SlicesOrRanges => Access::ReadInt,')
p.write_text(s)
