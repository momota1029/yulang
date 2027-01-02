//! The caller save area must be independent of the initial tree size.
use super::*;
use crate::recursive::branch::handlers::Op as Control;

#[test]
fn recursive_frames_do_not_snapshot_the_input_tree() {
    let lib = Prelude::standard().unwrap();
    let widths = |n: usize| {
        let children = (0..n)
            .map(|i| format!("node::text {i}"))
            .collect::<Vec<_>>()
            .join(",");
        let src = format!(
            "enum node:
    text int
    paragraph (list node)
our total (n:node): int =
    case n:
        node::text i -> i
        node::paragraph xs -> count xs
our count (xs:list node): int =
    case xs:
        [] -> 0
        [x, ..more] -> total x + count more
total (node::paragraph [{children}])"
        );
        let script = lib.compile_script(src.into()).unwrap();
        assert_eq!(
            script.run(&mut Vec::new(), 1024).unwrap(),
            [(n * (n - 1) / 2).to_string()]
        );
        let widths = script
            .steps
            .read()
            .iter()
            .filter_map(|step| {
                if let Step::Handler(op) = step
                    && let Control::Enter(code) = op.as_ref()
                    && code.snapshot
                {
                    Some(code.body_end - code.first)
                } else {
                    None
                }
            })
            .collect::<Vec<_>>();
        assert!(!widths.is_empty());
        widths
    };
    assert_eq!(widths(3), widths(64));
}
