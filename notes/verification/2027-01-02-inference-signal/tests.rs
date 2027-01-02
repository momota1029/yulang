// Compile the two notification modules with small substitutes for the
// compiler's syntax keys and scheme payloads.
use std::{
    cell::{Cell, OnceCell, RefCell},
    collections::HashMap as Map,
    rc::Rc,
    sync::{Arc, Weak},
};

mod progress;
mod signal;
use progress::{Progress, Verdict::*};

type Scheme = usize;
type Node = String;
type Pair = (usize, Answer);
struct Log(Vec<Pair>);
impl Log {
    fn items(&self) -> &[Pair] {
        &self.0
    }
}
struct Step {
    answers: Log,
}
struct Book {
    steps: Vec<Step>,
    plan: OnceCell<signal::Plan>,
}
struct Answer {
    eligible: bool,
    seen: Seen,
}
struct Seen {
    reads: Vec<Read>,
}
struct Read {
    body: Option<Node>,
    old: Option<Weak<Scheme>>,
}
#[derive(Default)]
struct Index {
    declarations: Map<Node, Rc<Definition>>,
}
#[derive(Default)]
struct Definition {
    inferred: Slot,
}
#[derive(Default)]
struct Slot(OnceCell<Arc<Scheme>>);
impl Slot {
    fn publish(&self, value: Arc<Scheme>) -> bool {
        if self.0.set(value).is_err() {
            return false;
        }
        signal::published(self, self.0.get().unwrap());
        true
    }
}

fn trace() -> bool {
    false
}
fn example(reads: Vec<Read>) -> Rc<Book> {
    Rc::new(Book {
        plan: OnceCell::new(),
        steps: vec![
            Step {
                answers: Log(Vec::new()),
            },
            Step {
                answers: Log(vec![(
                    4,
                    Answer {
                        eligible: true,
                        seen: Seen { reads },
                    },
                )]),
            },
        ],
    })
}

fn read(name: &str, value: &Arc<Scheme>) -> Read {
    Read {
        body: Some(name.into()),
        old: Some(Arc::downgrade(value)),
    }
}

#[test]
fn all_permutations_and_all_mismatch_masks() {
    fn visit(n: usize, mask: usize, used: usize, state: Progress) {
        if used == (1 << n) - 1 {
            let expected = if mask == 0 {
                Accept
            } else {
                Reject {
                    ordinal: mask.trailing_zeros() as usize,
                    written: true,
                }
            };
            assert_eq!(state.verdict(), expected);
        } else {
            assert_eq!(state.verdict(), Scan);
            for i in 0..n {
                if used & (1 << i) == 0 {
                    let mut next = state;
                    next.observe(i, mask & (1 << i) == 0, true);
                    visit(n, mask, used | (1 << i), next);
                }
            }
        }
    }
    for n in 0..=6 {
        for mask in 0..1 << n {
            visit(n, mask, 0, Progress::new(n));
        }
    }
}

#[test]
fn seed_then_write_two_aliases_and_repeat() {
    let mode = signal::mode();
    assert!(mode.memo && mode.shadow);
    let a = Arc::new(42);
    let b = Arc::new(42);
    let owner = Rc::new(Definition::default());
    let later = Rc::new(Definition::default());
    let mut index = Index::default();
    index.declarations.insert("a".into(), owner.clone());
    index.declarations.insert("b".into(), later.clone());
    index.declarations.insert("c".into(), later.clone());
    assert!(owner.inferred.publish(a.clone()));
    let book = example(vec![
        read("b", &a),
        read("a", &b),
        read("c", &b),
        read("b", &b),
    ]);
    let mut sub = None;
    let index = Rc::new(index);
    let pass = signal::Subscription::open(&mut sub, &index, Some(&book)).unwrap();
    assert_eq!(pass.predict(1, 0), Scan);
    assert!(later.inferred.publish(b.clone()));
    assert!(!later.inferred.publish(a));
    assert_eq!(
        pass.predict(1, 0),
        Reject {
            ordinal: 0,
            written: true
        }
    );
    assert!(Rc::ptr_eq(
        &pass,
        &signal::Subscription::open(&mut sub, &index, Some(&book)).unwrap()
    ));
}

#[test]
fn rebind_and_switch_books_do_not_receive_stale_writes() {
    let a = Arc::new(5);
    let book = example(vec![read("a", &a)]);
    let mut sub = None;
    let bind = || {
        Rc::new(Index {
            declarations: Map::from([("a".into(), Rc::new(Definition::default()))]),
        })
    };
    let old = bind();
    let now = bind();
    let stale = signal::Subscription::open(&mut sub, &old, Some(&book)).unwrap();
    let fresh = signal::Subscription::open(&mut sub, &now, Some(&book)).unwrap();
    old.declarations["a"].inferred.publish(Arc::new(7));
    assert_eq!(stale.predict(1, 0), Scan);
    assert_eq!(fresh.predict(1, 0), Scan);
    now.declarations["a"].inferred.publish(a.clone());
    assert_eq!(fresh.predict(1, 0), Accept);
    let new_book = example(vec![read("a", &Arc::new(5))]);
    let next = signal::Subscription::open(&mut sub, &now, Some(&new_book)).unwrap();
    assert_eq!(
        next.predict(1, 0),
        Reject {
            ordinal: 0,
            written: false
        }
    );
}

#[test]
fn unknown_and_negative_reads_force_ordered_scan() {
    let a = Arc::new(3);
    let f = Rc::new(Definition::default());
    f.inferred.publish(a.clone());
    let index = Rc::new(Index {
        declarations: Map::from([("a".into(), f)]),
    });
    let mut sub = None;
    for special in [
        read("b", &a),
        Read {
            body: None,
            old: Some(Arc::downgrade(&a)),
        },
        Read {
            body: Some("a".into()),
            old: None,
        },
    ] {
        let book = example(vec![special, read("a", &Arc::new(9))]);
        let pass = signal::Subscription::open(&mut sub, &index, Some(&book)).unwrap();
        assert_eq!(pass.predict(1, 0), Scan);
    }
}
