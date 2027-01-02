"""Build sibling modules from the current operators/inputs.rs and a candidate."""
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
parent = Path('crates/yu-core/src/effect/nominal/syntax/script/rows/graph/operators')
original = (parent/'inputs.rs').read_text()
chains = '--chains' in sys.argv
direct = '--direct' in sys.argv
if direct:
    variants = {'prior': Path(sys.argv[2]).read_text(),
                'sparse': Path(sys.argv[3]).read_text(), 'fused': original}
elif chains:
    from chains import candidate
    variants = {'prior': original, 'sparse': candidate(original, 'single'),
                'fused': candidate(original, 'prefix')}
else:
    sparse = subprocess.check_output([sys.executable, '-B', here/'sparse.py'], input=original, text=True)
    variants = {'prior': original, 'sparse': sparse, 'fused': Path(sys.argv[1]).read_text()}

timers = """
        std::hint::black_box(&inputs);
        times[INDEX] += clock.elapsed().as_nanos() as u64;
        let clock = std::time::Instant::now();
"""
for name, code in variants.items():
    start = code.index("    pub fn new(g:")
    end = code.index("    fn set_division", start)
    phase = code[start:end].replace("pub fn new(g: &mut Graph) -> Self {",
        "pub(super) fn phases(g: &mut Graph, times: &mut [u64]) {\n        let clock = std::time::Instant::now();")
    for j, line in enumerate(["        // The last temporary", "        inputs.seeds(g);", "        let roots = g"]):
        phase = phase.replace(line, timers.replace("INDEX", str(j)) + line)
    phase = phase.replace("        inputs\n    }", timers.replace("INDEX", "3") +
        "        drop(inputs);\n        times[4] += clock.elapsed().as_nanos() as u64;\n    }")
    rows = "self.entries.rows.len()" if not (direct or chains) and name == "sparse" else "self.entries.len()"
    methods = """
    pub(super) fn rows(&self) -> usize { ROWS }
    pub(super) fn order(&self) -> &[Id] { &self.order }
    pub(super) fn bytes() -> usize { size_of::<Entry>() }
    pub(super) fn state(&self, i: Id) -> (Id, Bound, bool, bool) {
        let e = self.entries[i];
        (e.mark, e.evidence.lower, e.evidence.live, e.evidence.structured)
    }
""".replace('ROWS', rows)
    (parent/(name+'.rs')).write_text(code[:end] + phase + methods + code[end:])

observer = (here/'observe.rs').read_text()
if direct or chains:
    observer = observer.replace('assert_eq!(lazy.reached(i), Some(answer.0));', '')
(parent/'observe.rs').write_text(observer)
p = parent.with_suffix('.rs')
s = p.read_text().replace('mod inputs;', 'mod inputs;\nmod prior;\nmod sparse;\nmod fused;\nmod observe;')
s = s.replace('        let mut inputs = inputs::Inputs::new(self);',
              '        observe::compare(self);\n        let mut inputs = inputs::Inputs::new(self);')
p.write_text(s)

if direct:
    # Count once outside the timed modules. The previous implementation
    # pushed one frame for each nonterminal vertex.
    markers = [
        ('            let slot = active.len();', 'inputs.frames += 1;'),
        ('                    let child = &mut inputs.entries[j];', 'inputs.leaves += 1;'),
        ('                total.transfer(ready, &g.ports[i], false);', 'inputs.edges += 1;'),
    ]
    counter = original.replace('    pub open: bool,',
        '    pub frames: usize, pub leaves: usize, pub edges: usize, pub open: bool,')
    counter = counter.replace('            open: false,', '            frames: 0, leaves: 0, edges: 0, open: false,')
    for marker, statement in markers:
        assert counter.count(marker) == 1
        counter = counter.replace(marker, statement + '\n' + marker)
    (parent/'counts.rs').write_text(counter)
    p.write_text(s.replace('mod observe;', 'mod observe;\nmod counts;'))
    extra = """
    restore(g);
    let counts = counts::Inputs::new(g);
    eprintln!("COUNT {:?}", [reached - terminal, counts.frames, counts.leaves, counts.edges]);
    drop(counts);
"""
    (parent/'observe.rs').write_text(observer.replace('    eprintln!(', extra + '    eprintln!(', 1))
