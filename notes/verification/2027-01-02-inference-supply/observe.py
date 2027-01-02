"""Instrument a private release build. The original dispatch call always runs last."""
from pathlib import Path
import sys

before = Path(sys.argv[1]).read_text()
path = Path(sys.argv[2])
current = path.read_text()


def section(s, start, end):
    a = s.index(start)
    return s[a:s.index(end, a)]


entry = "    pub(in super::super) fn prepare_dispatch("
prior = section(before, entry, "    // The only producers")
prior += section(before, "    fn plan_float_references", "    pub(in super::super) fn take_representations")
prior = prior.replace("prepare_dispatch(", "prior_dispatch(").replace("plan_float_references(", "prior_float(")
plain = section(current, entry, "    // The only producers").replace("prepare_dispatch(", "cell_dispatch(")
# Both measured methods see a graph whose sites have already been consumed.
# Neither publishes anything outside the isolated map. For calls with live
# sites, compare the cell decisions but omit them from the timer.
observe = r"""
    fn compare_cells(&mut self, only_cells: bool) {
        let saved = std::mem::take(&mut self.float_cells);
        self.prior_dispatch(false);
        let reference = std::mem::take(&mut self.float_cells);
        let mut seen = PortSet::default();
        let mut pending = Vec::new();
        if self.ports.iter().any(|p| p.lower == Bound::scalar(Base::Float)) {
            for site in &self.reference_centers {
                pending.extend([site.input, self.value_root(site.input)]);
            }
        }
        let mut cone_edges = 0;
        while let Some(i) = pending.pop() {
            if seen.insert(i) {
                cone_edges += self.before[i].len();
                pending.extend_from_slice(&self.before[i]);
            }
        }
        self.cell_dispatch(false);
        assert_eq!(self.float_cells, reference);
        let positive = reference.values().filter(|&&ok| ok).count();
        let wide = self.ports.iter().any(|p| p.lower.scalars.contains(Base::Float));
        let edges: usize = (0..self.ports.len()).map(|i| self.before[i].len()).sum();
        eprintln!("CELLS {} {} {} {} {} {} {} {} {}", only_cells as u8, wide as u8, self.ports.len(),
            edges, self.reference_centers.len(), reference.len(), positive, seen.len(), cone_edges);
        if only_cells {
            // One discarded pair then three pairs, rotating which side starts.
            // Keep equal map capacity. Clearing and map comparison are outside.
            for sample in 0..4 {
                for turn in 0..2 {
                    let old = (sample + turn) % 2 == 0;
                    self.float_cells.clear();
                    let start = std::time::Instant::now();
                    for _ in 0..32 {
                        if old {
                            std::hint::black_box(&mut *self).prior_dispatch(false);
                        } else {
                            std::hint::black_box(&mut *self).cell_dispatch(false);
                        }
                    }
                    let ns = start.elapsed().as_nanos();
                    assert_eq!(self.float_cells, reference);
                    eprintln!("LOCAL {sample} {} {ns}", old as u8);
                }
            }
        }
        self.float_cells = saved;
    }
"""
hook = "            self.plan_float_references();"
assert current.count(hook) == 1
current = current.replace(hook, """            self.compare_cells(sites.is_empty() && links.is_empty());
""" + hook)
path.write_text(current.replace(entry, prior + plain + observe + entry))
