//! An origin may be latent, conditional, or absorbed by a fully open consumer.
//! Exercise the public printer before applying any concrete argument.
use super::Prelude;
use crate::effect::{Mark, infer::Row};

pub(super) fn check(prelude: &Prelude) {
    let (script, types) = prelude
        .inspect_script(
            "our apply f x = f x
our compose f g x = f (g x)
our exposed f (g: _ -> [_] _) x = f (g x)
our twice f x = f (f x)
our chain f g h x = f (g (h x))
our either b f g x = if b: g x else: f (g x)
our two f g = ((\\x -> f (g x)), (\\y -> g y))
act ask:
    our get: () -> int
    our other: () -> int
our concrete f = f (ask::get())
our source () = ask::get()
our sibling () = ask::other()
our partial (g: _ -> [ask] _) x = catch (g x): ask::get(), k -> 0
our sub f (g: _ -> [ask] _) x = f (catch (g x): ask::get(), k -> 0)
our branch b f g (h: _ -> [_] _) x = (if b: f else: g) (h x)
my strict x y = x + 1
my later(x:[_] _) y = x
my via b f = (if b: f else: strict) (ask::get())
our mixed b = via b later
my read {run=later} = run (ask::get())
our empty () = read ({})
our recur(n:int, b:bool, f, g, k) = if n == 0: (if b: f else: g) (ask::get()) else: recur(n - 1, b, k, g, k)"
                .into(),
        )
        .unwrap();
    assert_eq!(
        types[0].1.as_deref(),
        Some("('a -> ['e] 'b) -> 'a -> ['e] 'b")
    );
    assert_eq!(
        types[1].1.as_deref(),
        Some("('a ['e] -> ['d] 'b) -> ('c -> ['e] 'a) -> 'c -> ['d, 'e?] 'b")
    );
    assert_eq!(
        types[2].1.as_deref(),
        Some("('a ['e] -> ['d] 'b) -> ('c -> ['e[_]] 'a) -> 'c -> ['d] 'b")
    );
    assert_eq!(
        types[3].1.as_deref(),
        Some("(('a | 'b) ['e] -> ['e] 'b) -> 'a -> ['e] 'b")
    );
    let scheme = |name: &str| &script.schemes().iter().find(|s| s.0 == name).unwrap().1;
    // Read the real declaration IDs. The handled set must remove only
    // ask::get, and must leave a nonzero outer coordinate untouched.
    let key = |name| {
        scheme(name)
            .activate(&[], &[Row::new()])
            .unwrap()
            .steps
            .pop()
            .unwrap()
            .into_iter()
            .next()
            .unwrap()
    };
    let get = key("source");
    let other = key("sibling");
    let protected = Mark {
        weight: vec![-1, 2],
        ..get.clone()
    };
    let actual = scheme("partial")
        .activate(
            &[Row::from([get, protected.clone(), other.clone()])],
            &[Row::new(), Row::new()],
        )
        .unwrap();
    assert_eq!(actual.steps[1], Row::from([protected, other]));

    for (name, inputs, opened) in [
        ("compose", 2, false),
        ("exposed", 2, true),
        ("chain", 3, false),
    ] {
        let scheme = scheme(name);
        // A nonzero signed prefix must neither cancel the new boundary
        // nor let a consumer handle the request.
        let requests: Row = [vec![], vec![0, 0], vec![-1], vec![-1, 2]]
            .into_iter()
            .map(|weight| Mark {
                parent: 7,
                op: 2,
                weight,
            })
            .collect();
        let mut callbacks = vec![Row::new(); inputs];
        callbacks[inputs - 1] = requests.clone();
        let args = vec![Row::new(); inputs + 1];
        for used in 0..(1 << (inputs - 1)) {
            for passed in [false, true] {
                let a = scheme
                    .activate_routes(
                        &callbacks,
                        &args,
                        |i| used & (1 << i) != 0,
                        |_, m| {
                            assert!(opened && m.weight.iter().all(|&x| x == 0));
                            passed
                        },
                    )
                    .unwrap();
                let all = used == (1 << (inputs - 1)) - 1;
                let expected: Row = requests
                    .iter()
                    .filter(|m| all && (!opened || passed || m.weight.iter().any(|&w| w != 0)))
                    .cloned()
                    .collect();
                assert_eq!(a.steps.last(), Some(&expected), "{name}: {used} {passed}");
            }
        }
    }
}
