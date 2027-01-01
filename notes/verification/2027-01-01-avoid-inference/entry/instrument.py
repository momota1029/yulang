"""Use the shared disposable-archive counters with an inert run_selected callback."""
from pathlib import Path
import runpy
import sys

tree = Path(sys.argv[1])
# Keep the same insertion point in the receiver-driven entry path.
handler = tree / "crates/yu-core/src/effect/nominal/syntax/script/rows/source/handler.rs"
code = handler.read_text()
if "g.plan_constructions(body.driver(), None);" in code:
    handler.write_text(code.replace("g.plan_constructions(body.driver(), None);",
                                    "let d = body.driver(); g.plan_constructions(d, None);"))
runpy.run_path("notes/verification/2027-01-01-avoid-inference/work.py")
source = tree / "crates/yu-core/examples/inference_work.rs"
before = source.read_text()
prefix, marker, labels = before.partition('    println!("case,stage,events,units");')
assert marker and labels.count(" in [") == 1
stages = labels.split(" in [", 1)[1].split("].into_iter()", 1)[0]
source.write_text(prefix + r'''    use yu_core::effect::nominal::syntax::script::RunTarget;
    println!("case,target,stage,entry,entry_units,total,total_units");
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let text = fs::read_to_string(&path).unwrap();
        let mut cut = None;
        take_inference_work();
        let result = lib.run_selected(text.into(), Some(&path), false, true, |target| {
            let work = take_inference_work();
            let kind = match target {
                RunTarget::Script(..) => "script",
                RunTarget::Registers(_) => "registers",
            };
            assert!(cut.replace((kind, work)).is_none());
            Ok(vec![])
        });
        let residual = take_inference_work();
        result.unwrap_or_else(|e| panic!("{}: {e:?}", path.display()));
        let (target, entry) = cut.expect("the callback must run exactly once");
        let name = path.file_stem().unwrap().to_str().unwrap();
        for ((stage, (n, u)), (m, v)) in [STAGES].into_iter().zip(entry).zip(residual) {
            println!("{name},{target},{stage},{n},{u},{},{}", n + m, u + v);
        }
    }
}
'''.replace("STAGES", stages))
