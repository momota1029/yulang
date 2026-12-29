use super::*;
use crate::recursive::branch::{Binding, Bindings, Value, action::Action, compile::Mode};
use Expr::{Abort, Ascribe, Binary, Branch, Display, Literal, Read, Select};

// An empty incremental compilation retains the full head and call graphs.
// Compare the public signature, private masks, selected instructions and
// first error after the script's diagnostic remapping.
fn compare(cells: Vec<Expr>, links: Links) -> bool {
    let slots = (0..cells.len()).map(Binding::Value).collect::<Vec<_>>();
    let run = |mode| {
        let entry = Function {
            bindings: cells.clone(),
            body: Literal(Value::Bit(false)),
        };
        let solved = super::super::solve(
            vec![entry],
            Some(Bindings::Table(&slots)),
            None,
            Links {
                equal: links.equal.clone(),
                flow: links.flow.clone(),
            },
            mode,
        )?;
        if mode == Mode::Script {
            assert!(matches!(solved.bodies, Bodies::Scalars { .. }));
            #[cfg(feature = "syntax")]
            assert!(solved.ordered());
        }
        #[cfg(feature = "syntax")]
        let masks = {
            assert_eq!(solved.initializers(), cells.len());
            let read = solved.solved_types();
            assert_eq!(read(usize::MAX), None);
            assert_eq!(read(cells.len()), None);
            (0..cells.len()).map(read).collect::<Vec<_>>()
        };
        let program = solved.link(None)?;
        #[cfg(feature = "syntax")]
        assert!(
            masks
                .into_iter()
                .eq((0..cells.len()).map(program.solved_types()))
        );
        let signature = program.signature(0);
        let image = program.into_image();
        let bytes = serde_json::to_vec(&image).unwrap();
        image.link().unwrap();
        Ok((signature, bytes))
    };
    let module = |d: Diagnostic| d.error;
    let full = run(Mode::Incremental).map_err(module);
    let direct = run(Mode::Script).map_err(module);
    assert_eq!(
        direct, full,
        "{cells:?}, equal {:?}, flow {:?}",
        links.equal, links.flow
    );
    direct.is_ok()
}

fn int() -> Expr {
    Literal(Value::Num(3.into()))
}

fn stop() -> Expr {
    Abort(Box::new(Literal(Value::Text("stop".into()))))
}

fn binary(op: Op, x: Expr, y: Expr) -> Expr {
    Binary(op, Box::new(x), Box::new(y))
}

#[test]
fn nested_selections_keep_jump_targets_and_prune_only_after_solving() {
    let gate = || Literal(Value::Bit(false));
    let inner = || Select(vec![(gate(), stop()), (gate(), Read(1))], Box::new(int()));
    let outer = Select(
        vec![(gate(), inner()), (gate(), Read(2)), (gate(), inner())],
        Box::new(Branch(Box::new(stop()), Box::new(int()), Box::new(stop()))),
    );
    let mut cells = vec![
        int(),
        Literal(Value::float(1.25)),
        outer,
        binary(Op::Add, Read(3), int()),
    ];
    let links = || Links {
        equal: vec![(0, 1)],
        flow: vec![],
    };
    assert!(compare(cells.clone(), links()));
    cells.push(Ascribe(Union::atom(Base::Int), Box::new(Read(4))));
    assert!(!compare(cells, links()));
}

#[test]
fn stop_demands_are_local_even_through_an_empty_selection() {
    let links = |target| Links {
        equal: vec![],
        flow: vec![(0, target)],
    };
    let cells = vec![
        int(),
        stop(),
        Select(vec![], Box::new(Read(2))),
        Display(Box::new(Read(3))),
    ];
    assert!(!compare(cells.clone(), links(1)));
    assert!(compare(cells, links(2)));
}

#[test]
fn action_code_survives_projection_of_its_result() {
    use crate::effect::{Instr, Value as V};
    let action = Action::new(Instr::Lit(V::Int(7)), &|_, _| true)
        .unwrap()
        .close(10)
        .unwrap();
    assert!(compare(
        vec![
            Expr::Action(Box::new(action)),
            binary(Op::Add, int(), Read(1))
        ],
        Links::default(),
    ));
}

#[test]
fn raw_masks_and_numeric_precision_match_the_full_solver_across_links() {
    let seeds = [
        int(),
        Literal(Value::Bit(true)),
        Literal(Value::Text("a".into())),
        binary(Op::Div, int(), int()),
        Literal(Value::float(1.25)),
        Ascribe(
            Union::atom(Base::Int).join(Union::atom(Base::Str)),
            Box::new(int()),
        ),
        stop(),
    ];
    for a in &seeds {
        for b in &seeds {
            for op in [
                Op::Add,
                Op::Sub,
                Op::Mul,
                Op::Div,
                Op::Less,
                Op::Eq,
                Op::Greater,
            ] {
                for links in [
                    Links::default(),
                    Links {
                        equal: vec![(0, 1)],
                        flow: vec![],
                    },
                    Links {
                        equal: vec![],
                        flow: vec![(1, 2)],
                    },
                    Links {
                        equal: vec![],
                        flow: vec![(3, 2), (2, 0)],
                    },
                ] {
                    compare(
                        vec![
                            a.clone(),
                            b.clone(),
                            Read(1),
                            binary(op, Read(3), Read(2)),
                            binary(Op::Add, Read(4), Read(1)),
                        ],
                        links,
                    );
                }
            }
        }
    }
}

#[test]
fn a_private_capture_rejects_its_own_slot_before_later_invalid_reads() {
    // Corrupt the lowered instructions after the source eligibility
    // check. Neither a self-read nor a later read may escape publication.
    let mut solved = solve(
        Function {
            bindings: vec![int(), Read(1), Read(2)],
            body: Literal(Value::Bit(false)),
        },
        Links::default(),
    )
    .unwrap();
    let Bodies::Scalars { code, .. } = &mut solved.bodies else {
        unreachable!()
    };
    code[2][0] = I::Capture(1);
    code[3][0] = I::Capture(99);
    let Err(error) = solved.link(None) else {
        panic!("accepted forward capture")
    };
    assert_eq!(error.function, 2);
    assert_eq!(error.error, Error::Inconsistent);
}
