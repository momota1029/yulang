"""Count visits on a disposable tree and check each reused slice by direct replay."""
from pathlib import Path
import runpy
import sys


def stages(script, insert, step):
    surface = script.parent / "surface"
    bindings = script / "bindings"
    dependencies = bindings / "dependencies.rs"
    projection = bindings / "dependencies/projection.rs"
    insert(surface / "sparse.rs", "let kind = YulangLanguage::kind_from_raw(node.kind());",
           step("sparse"))
    insert(dependencies, "let mut walk = walk::Walk::new(body, &green);", step("bodies_read"))
    insert(dependencies, "while let Some(kind) = walk.next() {", step("read_nodes"))
    if not projection.exists():
        insert(surface.with_suffix(".rs"), "stack.iter().any(|frame| {", step("ancestor"))
        insert(script / "linked.rs", "for node in ty.ancestors().skip(1) {", step("member"))
        return
    insert(projection, "slice.replay(reads, name, bound);", step("reuse", "slice.range.len()"))
    insert(projection, "if self.minima[mid] > depth {", step("branches"), True)
    insert(projection, "for (threshold, event) in &self.entries[range] {", step("leaves"))
    insert(projection, "emit(event);", step("candidates"))
    insert(projection, "self.events.entries.push((threshold, event));", step("saved"))
    # Save all counters before the comparison. The shadow scan must not
    # contribute to the work reported for the candidate.
    insert(projection, "slice.replay(reads, name, bound);", """
        let counts = crate::take_inference_work();
        let empty = || Reads {
            inline_types: reads.inline_types.as_ref().map(|_| Vec::new()),
            case_choices: reads.case_choices.as_ref().map(|_| CaseChoices::default()),
            ..Reads::default()
        };
        let mut expected = empty();
        expected.scan(link, body, name, bound);
        let mut actual = empty();
        slice.replay(&mut actual, name, bound);
        assert_eq!(actual.references, expected.references);
        assert_eq!(actual.qualified, expected.qualified);
        assert_eq!(actual.recursive, expected.recursive);
        assert_eq!(actual.inline_types, expected.inline_types);
        assert_eq!(actual.case_choices.map(|c| c.patterns), expected.case_choices.map(|c| c.patterns));
        crate::WORK.set(counts);
    """)


if __name__ == "__main__":
    tree = Path(sys.argv[1])
    main = Path(__file__).resolve().parents[1] / "2026-12-31-main-inference/work.py"
    runpy.run_path(str(main))["prepare"](tree, stages)
