use super::*;
use std::cell::Cell;

thread_local! {
    pub(super) static ELIDED: Cell<usize> = const { Cell::new(0) };
}

#[test]
fn ordinary_first_calls_use_the_interface() {
    let lib = Prelude::standard().unwrap();
    for expr in ["id 1", "id(1)", "id: 1"] {
        ELIDED.set(0);
        let source = format!("our id x = x\nmy result = {expr}\nsay: result");
        lib.check_at(source.into(), None, true).unwrap();
        assert!(ELIDED.get() > 0, "{expr}");
    }
}

#[test]
fn preserve_late_arrows_equal_offsets_and_forks() {
    let mut g = Graph::default();
    let late = g.port();
    let input = g.port();
    let output = g.port();
    let stage = |latent| Arrow {
        input,
        output,
        latent,
    };
    let rows: Vec<_> = (0..6).map(|_| g.row()).collect();
    for &r in &rows[1..3] {
        g.direct_stage(stage(r));
    }
    let live = g.arrow(input, output, rows[3]);
    g.direct_stage(stage(rows[4]));
    g.install_arrow(late, stage(rows[0]));
    assert_eq!(g.logical_id(late), 0);
    assert_eq!(g.logical_id(live), 5);
    assert_eq!(g.structural_budget(), TREE_LIMIT + 4 * 7);
    let mut copy = g.snapshot();
    copy.direct_stage(stage(rows[5]));
    let read = |g: &Graph| g.all_arrows().map(|a| a.latent).collect::<Vec<_>>();
    assert_eq!(read(&g), rows[..5]);
    assert_eq!(read(&copy), rows);
    assert_eq!(g.structural_budget() + 4, copy.structural_budget());
}

#[test]
fn hash_walk_and_budget_match_a_graph_with_real_roots() {
    let (mut g, mut full) = (Graph::default(), Graph::default());
    let mut old = vec![];
    let mut table = PortMap::default();
    let mut joins = PortSet::default();
    let latent = g.row();
    assert_eq!(full.row(), latent);
    for i in 0..192 {
        if i > 8 && i % 3 == 0 {
            for _ in 0..(i % 5) {
                g.direct_stage(Arrow {
                    input: 0,
                    output: 1,
                    latent,
                });
                full.arrow(0, 1, latent);
            }
        }
        assert_eq!(g.port(), i);
        old.push(full.port());
        assert_eq!(g.logical_id(i), old[i]);
        for key in [i, i / 2, 0] {
            g.insert_join(key);
            joins.insert(old[key]);
            if i % 2 == 0 {
                g.insert_list(key, i);
                table.insert(old[key], old[i]);
            } else {
                assert_eq!(
                    old[g.list_or_insert(key, i)],
                    *table.entry(old[key]).or_insert(old[i])
                );
            }
        }
        assert!(
            g.ordered_items()
                .map(|k| old[k])
                .eq(table.values().copied())
        );
        assert!(g.ordered_joins().map(|k| old[k]).eq(joins.iter().copied()));
        assert_eq!(g.structural_budget(), full.structural_budget());
    }
}

#[test]
fn pending_call_and_list_layout_belong_to_their_own_graph() {
    let mut buffers = Buffers::default();
    let (mut copy, f) = buffers.use_for(Graph::default(), |g| {
        let input = g.port();
        let output = g.port();
        let latent = g.row();
        let f = g.direct_stage(Arrow {
            input,
            output,
            latent,
        });
        let list = g.port();
        g.insert_list(list, input);
        g.insert_join(list);
        let copy = g.snapshot();
        g.insert_list(list, output);
        g.insert_join(input);
        assert!(g.ordered_items().eq([output]));
        (copy, f)
    });
    buffers.use_for(Graph::default(), |g| {
        assert!(!g.has_direct());
        assert_eq!(g.structural_budget(), TREE_LIMIT);
        assert_eq!(g.ordered_items().count(), 0);
        let output = g.port();
        let input = g.port();
        let latent = g.row();
        let next = g.direct_stage(Arrow {
            input,
            output,
            latent,
        });
        assert_eq!(next.callable(g).input, input);
    });
    let old = f.callable(&mut copy);
    assert_eq!(old.input, 0);
    assert_eq!(old.output, CallTarget::Value(1));
    assert!(copy.ordered_items().eq([old.input]));
    assert!(copy.ordered_joins().eq([2]));
}

#[test]
fn list_and_arrow_on_one_port_preserve_both_witnesses() {
    for list_first in [true, false] {
        let mut g = Graph::default();
        let head = g.port();
        let input = g.port();
        let item = g.port();
        let output = g.port();
        let latent = g.row();
        if list_first {
            g.insert_list(head, item);
        }
        g.install_arrow(
            head,
            Arrow {
                input,
                output,
                latent,
            },
        );
        if !list_first {
            g.insert_list(head, item);
        }
        assert_eq!(g.arrow_at(head).unwrap().input, input);
        assert_eq!(g.list_center(head), Some(item));
        assert!(matches!(
            g.initial_shapes().head(head),
            shape::Shape::Conflict
        ));
    }
}

#[test]
fn aligned_owners_change_once_even_when_their_items_are_lists() {
    let mut g = Graph::default();
    let low = g.port();
    let high = g.port();
    let latent = g.row();
    g.direct_stage(Arrow {
        input: low,
        output: high,
        latent,
    });
    let one = g.list(low, true);
    let two = g.list(high, true);
    let alias = g.list(high, false);
    let nest = g.list(two, true);
    let saved = g.snapshot();
    let mut centers = lists::Centers::default();
    centers
        .align(&mut g, one, two, low, &mut Expansion::default())
        .unwrap();
    assert!(centers.finish(&mut g));
    assert_eq!(g.list_center(alias), Some(low));
    assert_eq!(g.list_center(two), Some(low));
    assert_eq!(g.list_center(nest), Some(two));
    assert_eq!(saved.list_center(alias), Some(high));
    assert_eq!(g.list_heads, saved.list_heads);
}

#[test]
fn builtin_applications_consume_the_known_prefix() {
    let lib = Prelude::standard().unwrap();
    for expr in [
        "builtin::str_trim x",
        "builtin::str_trim(x)",
        "builtin::str_trim: x",
        "builtin::length x",
        "builtin::int_mod x 17",
    ] {
        ELIDED.set(0);
        let source = format!("our f x = {expr}");
        lib.check_at(source.into(), None, true).unwrap();
        let stages = if expr == "builtin::int_mod x 17" {
            2
        } else {
            1
        };
        assert!(ELIDED.get() >= stages, "{expr}");
    }
}

#[test]
fn projected_demands_and_column_gaps_share_physical_offsets() {
    let mut g = Graph::default();
    let a = g.port();
    g.omit_columns(2);
    let mut earlier = g.snapshot();
    assert!(!g.has_projected_demands());
    g.reserve_projection_gap(3);
    g.omit_columns(4);
    let b = g.port();
    g.omit_columns(1);
    let c = g.port();
    g.omit_columns(3);
    assert!(g.has_projected_demands());
    assert_eq!([a, b, c].map(|i| g.logical_id(i)), [0, 10, 12]);
    assert_eq!(g.structural_budget(), TREE_LIMIT + 4 * 16);
    let d = earlier.port();
    assert!(!earlier.has_projected_demands());
    assert_eq!(earlier.logical_id(d), 3);
    assert_eq!(earlier.structural_budget(), TREE_LIMIT + 4 * 4);
}

#[test]
fn saved_and_immediate_arguments_leave_only_the_escaping_arrows() {
    use crate::inference::ValuePrefix;
    for saved in 0..=3 {
        let mut ty = Ty::Output(vec![0, 2], Bound::NEVER);
        for i in (0..3).rev() {
            ty = Ty::Arrow(
                Arc::new(Ty::Input(i, None)),
                Arc::new(ArrowRows::pure_application()),
                Arc::new(ty),
            );
        }
        let mut g = Graph::default();
        let values: Vec<_> = (0..saved).map(|_| g.port()).collect();
        let local = stored::Local {
            scheme: Arc::new(Scheme::scalar_function(ty, None, Box::default())),
            arguments: values.iter().map(|&i| (i, None, None)).collect(),
            prefix: ValuePrefix::new([true; 3].into_iter()),
            // The first argument, if present, is a capture.
            applied: values.len().saturating_sub(1),
            lambda_value: true,
        };
        for written in 0..=3 - saved {
            let start = g.next_port();
            let skipped = g.direct.stages.len();
            let mut result = local.instantiate_target(&mut g, None, written);
            assert_eq!(g.direct.stages.len() - skipped, saved + written);
            // Three fresh formals, one result and every unapplied arrow.
            assert_eq!(g.next_port() - start, 4 + 3 - (saved + written));
            for (n, &value) in values.iter().enumerate() {
                assert!(g.pending.contains(&(value, start + n)));
            }
            let now = g.row();
            for _ in 0..written {
                assert!(result.value().is_none());
                let arg = g.port();
                result = g.apply_stage(result, arg, None, now, None);
            }
            let mut out = result.expect_value();
            for _ in saved + written..3 {
                out = g.arrow_at(out).unwrap().output;
            }
            assert_eq!(out, start + 3);
        }
    }
}

#[test]
fn selected_receiver_consumes_the_first_arrow_with_fresh_type_parameters() {
    let lib = Prelude::standard().unwrap();
    let source = "struct box 'a {value:'a} with:
    our b.getter = b.value
my a = (box {value:3}).getter
my b = (box {value:true}).getter";
    ELIDED.set(0);
    lib.check_at(source.into(), None, true).unwrap();
    assert!(ELIDED.get() >= 2);
    let partial = "struct box 'a {value:'a} with:
    our b.pair x = (b.value,x)
my hold = (box {value:5}).pair
say: (hold 9,(box {value:true}).pair 7)";
    let mut output = Vec::new();
    lib.compile_script(partial.into())
        .unwrap()
        .run(&mut output, 4096)
        .unwrap();
    assert_eq!(output, b"((5, 9), (true, 7))\n");
}

#[test]
fn selected_receiver_includes_the_latent_effect_at_the_dot() {
    let lib = Prelude::standard().unwrap();
    let source = "act ask:
    our get: int -> int
struct cell {v:int} with:
    our c.read = ask::get c.v
say: (cell {v:1}).read";
    let error = lib.check_at(source.into(), None, false).err().unwrap();
    assert!(matches!(error.cause, Cause::Unhandled(_)));
    assert_eq!(error.operation.as_deref(), Some("ask::get"));
    assert_eq!(&source[error.range], "ask");
}
