use super::*;
use Op::*;
use fixtures::*;
use yu_core::effect::bytecode::{Program, Pulse, Runtime};

// Check every sequence of four frames in this alphabet. On a miss,
// compare the exact signed coordinates, not only visible/hidden.
#[test]
fn all_four_frame_paths() {
    for id in 0..7usize.pow(4) {
        let mut choice = id;
        let mut ops = vec![num(10), Request(A, 0), Var(0)];
        let mut body = 1;
        for layer in 0..4 {
            let f = match choice % 7 {
                h @ 0..=1 => {
                    ops.push(num(100 + layer));
                    Handler(if h == 0 { A } else { B }, body, 2, ops.len() - 1)
                }
                2 => Op::Boundary(super::Boundary::Protect(0, Permission::Hidden), body),
                3 => Op::Boundary(super::Boundary::Release(0, Permission::Hidden), body),
                4 => Op::Boundary(super::Boundary::Protect(1, Permission::Hidden), body),
                5 => Op::Boundary(super::Boundary::Release(1, Permission::Hidden), body),
                _ => Op::Boundary(
                    super::Boundary::Protect(0, Permission::Only(vec![A.0])),
                    body,
                ),
            };
            choice /= 7;
            body = ops.len();
            ops.push(f);
        }
        let p = Program::new(Term::new(ops).unwrap());
        let vm = Runtime::new(&[]);
        let expected = vm.drive(vm.start(&p, vec![]), 200);
        for select in [false, true] {
            let code = Code::lower(&p.entries()[0], select);
            for mode in Mode::ALL {
                let actual = code.run(mode, &mut Stats::default(), 200);
                match (&expected, actual) {
                    (Pulse::Done(x), Ok(V::Leaf(y))) => {
                        assert_eq!(x.as_word(), Some(&y), "path {id}")
                    }
                    (Pulse::Request(q), Err(Stop::Request(k, V::Leaf(v), w, saved))) => {
                        assert_eq!(q.occurrence.key, k);
                        assert_eq!(q.payload.as_word(), Some(&v));
                        assert_eq!(w.len(), q.occurrence.weights().len());
                        for (i, weight) in w {
                            assert_eq!(
                                q.occurrence.weights().get(&i),
                                Some(&weight.into()),
                                "path {id}"
                            );
                        }
                        assert_eq!(saved.len(), 4);
                    }
                    _ => panic!("path {id}, selective={select}, mode={mode:?}"),
                }
            }
        }
    }
}

#[test]
fn original_script_and_its_unhandled_variant() {
    use yu_core::effect::nominal::syntax::{Cause, Prelude};
    let lib = Prelude::standard().unwrap();
    let input = r"act ask:
    our get: () -> int
our g h = catch (ask::get() + h 0):
    ask::get(), k -> k
    v -> \_ -> v
my k = g (\i -> ask::get() * 100)
say (catch (k 1): ask::get(), k2 -> k2 7)
say (catch (k 2): ask::get(), k2 -> k2 8)";
    let script = lib.compile_script(input.into()).unwrap();
    let mut out = Vec::new();
    script.run(&mut out, 16).unwrap();
    assert_eq!(out, b"701\n802\n");
    let invalid = input.replace("(catch (k 2): ask::get(), k2 -> k2 8)", "(k 2)");
    let err = lib.compile_script(invalid.into()).err().unwrap();
    assert!(matches!(err.cause, Cause::Unhandled(_)));
}

// Two successive sends exercise the floor after returning to the
// same label through a captured continuation. Each layer answers with
// its own position, so selecting a shadowed handler is observable.
#[test]
fn all_two_request_paths_with_shadowing() {
    let keys = [A, B, (2, 0)];
    for first in keys {
        for second in keys {
            for id in 0..3usize.pow(4) {
                let mut choice = id;
                let mut ops = vec![
                    Lit(Word::Unit),
                    Request(first, 0),
                    Request(second, 0),
                    Pair(1, 2),
                    Var(0),
                    Var(1),
                ];
                let mut body = 3;
                let inner = (0..4).map(|_| {
                    let key = keys[choice % keys.len()];
                    choice /= keys.len();
                    key
                });
                // The last six handlers can always answer both requests.
                for (i, key) in inner.chain(keys).chain(keys).enumerate() {
                    ops.push(num(i as i32));
                    ops.push(App(5, ops.len() - 1));
                    ops.push(Handler(key, body, 4, ops.len() - 1));
                    body = ops.len() - 1;
                }
                let p = Program::new(Term::new(ops).unwrap());
                let vm = Runtime::new(&[]);
                let Pulse::Done(result) = vm.drive(vm.start(&p, vec![]), 1000) else {
                    panic!("oracle {first:?} {second:?} {id}");
                };
                for select in [false, true] {
                    let code = Code::lower(&p.entries()[0], select);
                    for mode in Mode::ALL {
                        let Ok(v) = code.run(mode, &mut Stats::default(), 1000) else {
                            panic!("candidate {first:?} {second:?} {id} {mode:?}");
                        };
                        super::tests::same(&v, &result);
                    }
                }
            }
        }
    }
}
