use yu_core::effect::nominal::syntax::{Prelude, script::Incremental};
fn main() {
    let lib = Prelude::standard().unwrap();
    let mut comparisons = 0;
    let mut edits = 0;
    let mut reindexed = 0;
    let mut failed = 0;
    for edges in 0..64usize {
        let mut lines = Vec::new();
        for i in 0..3 {
            let to = (edges >> (2 * i)) & 3;
            let body = if to == 3 {
                format!("{}", i + 7)
            } else {
                format!("f{to} x")
            };
            lines.push(format!("our f{i} x = {body}"));
        }
        lines.insert(1, "say 9".into());
        lines.push("say (f0 0)".into());
        let base = lines.join("\n");
        for slot in 0..=lines.len() {
            let mut s = Incremental::default();
            s.inspect_script(base.as_str().into())
                .unwrap_or_else(|e| panic!("{e:?} {base}"));
            let mut text = base.clone();
            let mut at = lines
                .iter()
                .take(slot)
                .map(|x| x.len() + 1)
                .sum::<usize>()
                .min(text.len());
            for (step, body) in [
                "our fresh z = fresh (f2 (f1 z))",
                "our caller z = fresh (f0 z)",
            ]
            .into_iter()
            .enumerate()
            {
                let insert = if at == text.len() {
                    format!("\n{body}")
                } else {
                    format!("{body}\n")
                };
                text.insert_str(at, &insert);
                let (a, ta) = s
                    .inspect_edit(at..at, &insert)
                    .unwrap_or_else(|e| panic!("local {e:?} {text}"));
                let (b, tb) = lib
                    .inspect_script(text.as_str().into())
                    .unwrap_or_else(|e| panic!("full {e:?} {text}"));
                assert_eq!(ta, tb, "{text}");
                assert_eq!(s.stats().reindexed_objects, 3 + step, "{text}");
                reindexed += s.stats().reindexed_objects;
                edits += 1;
                for depth in [0, 1, 2, 5, 64] {
                    let (mut x, mut y) = (Vec::new(), Vec::new());
                    let run = a.run(&mut x, depth);
                    failed += usize::from(run.is_err());
                    assert_eq!(
                        format!("{run:?}"),
                        format!("{:?}", b.run(&mut y, depth)),
                        "{text} {depth}"
                    );
                    assert_eq!(x, y, "{text} {depth}");
                    comparisons += 1;
                }
                at = if slot % 2 == 0 { 0 } else { text.len() };
            }
        }
    }
    println!("closure edits={edits} reindexed={reindexed} runs={comparisons} errors={failed}");
}
