"""Run both dictionary grouping rules on identical inputs in a disposable archive."""
from pathlib import Path
import runpy
import sys


def stages(script, insert, step):
    graph = script / "rows/graph"
    operators = graph / "operators.rs"
    # Compare work items, including a root per initial request. Both
    # algorithms check liveness again when following a supplier edge.
    before = step("old", "old_visits.get()")
    after = step("new", "new_visits.get()")
    skipped = step("distinct", "n")
    eligible = step("incremental", "g.operators.len()")
    merged = step("merged", "n - self.operators.len()")
    wave = step("group_waves", "self.removed.len()")
    insert(graph / "operators/sharing.rs", "state.run(g, live, upper);", eligible, True)
    insert(graph / "operators/sharing.rs", "self.removed.sort_unstable();", wave)
    old = """if sharing::repeated(&self.operators) {
            inputs.group(self);
            self.group_operators(|i| inputs.get(i).live, upper);
        }"""
    both = """if self.operators.len() > 1 {
            inputs.group(self);
            let mut prior = self.clone();
            let n = self.operators.len();
            let mut old_upper = UpperDelta(upper.0.clone());
            let old_visits = std::cell::Cell::new(0usize);
            let new_visits = std::cell::Cell::new(0usize);
            prior.group_aliased(|i| {
                old_visits.set(old_visits.get()+1);
                inputs.get(i).live
            }, &mut old_upper);
            if sharing::repeated(&self.operators) {
                self.group_operators(|i| {
                    new_visits.set(new_visits.get()+1);
                    inputs.get(i).live
                }, upper);
            } else { SKIPPED }
            assert_eq!(prior.operators,self.operators);
            assert_eq!(old_upper.0,upper.0);
            for i in 0..self.ports.len() {
                assert_eq!(prior.before[i],self.before[i]);
                assert_eq!(prior.ports[i].dividing(), self.ports[i].dividing());
                assert_eq!(format!("{:?}",prior.operator_sites.get(&i)),
                           format!("{:?}",self.operator_sites.get(&i)));
            }
            BEFORE AFTER MERGED
        }"""
    text = operators.read_text()
    assert text.count(old) == 1
    operators.write_text(text.replace(old, both.replace("SKIPPED", skipped)
        .replace("BEFORE", before).replace("AFTER", after).replace("MERGED", merged)))


if __name__ == "__main__":
    tree = Path(sys.argv[1])
    main = Path(__file__).resolve().parents[1] / "2026-12-31-main-inference/work.py"
    runpy.run_path(str(main))["prepare"](tree, stages)
    driver = tree / "crates/yu-core/examples/inference_work.rs"
    text = driver.read_text()
    check = "lib.check_at(text.into(),Some(&path),false).unwrap();"
    assert text.count(check) == 1
    driver.write_text(text.replace(check, """let ok = lib.check_at(text.into(),Some(&path),false).is_ok();
        assert_eq!(ok, !path.to_str().unwrap().ends_with("_bad.yu"));"""))
