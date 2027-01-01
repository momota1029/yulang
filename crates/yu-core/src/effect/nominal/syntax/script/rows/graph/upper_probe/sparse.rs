//! End-to-end evidence for the sparse interface and the waiting set.
//! The original DFS still drives order-sensitive clients. Its projection
//! is a useful independent reference for set-valued observations.
use super::*;
use weak::positions::port;

#[derive(Clone, Default)]
pub(in super::super) struct Trace {
    pub(in super::super) writes: usize,
    pub(in super::super) popped: usize,
    pub(in super::super) trace: Vec<usize>,
    pub(in super::super) sent: Vec<(Id, bool)>,
    graph: String,
    skip: bool,
    roots: Vec<Id>,
    inputs: Option<(Vec<Id>, Vec<Id>)>,
}

thread_local! {
    static SAMPLES: RefCell<Option<Vec<Trace>>> = const {RefCell::new(None)};
}

impl Trace {
    pub(in super::super) fn begin(
        stack: &[(Id, usize)],
        skip: bool,
        table: Option<&[bool]>,
    ) -> Option<Self> {
        SAMPLES.with_borrow(Option::is_some).then(|| Self {
            skip,
            writes: table.map_or(0, <[bool]>::len),
            roots: stack.iter().map(|p| p.0).collect(),
            ..Self::default()
        })
    }

    pub(in super::super) fn finish(mut self, g: &Graph) {
        let mut old = BTreeSet::new();
        g.interface(self.roots.iter().copied(), |i, pos| {
            assert!(old.insert((i, pos)));
        });
        assert_eq!(old.len(), self.sent.len());
        assert_eq!(old, self.sent.iter().copied().collect());
        self.graph = g
            .ports
            .iter()
            .enumerate()
            .map(|p| port(g, p))
            .collect::<Vec<_>>()
            .join(",");
        SAMPLES.with_borrow_mut(|s| s.as_mut().unwrap().push(self));
    }

    fn replay(&self) -> String {
        let sample = format!(
            "⟨#[{}], {}, {:?}, {}, {:?}, {:?}, {}⟩",
            self.graph, self.skip, self.roots, self.popped, self.trace, self.sent, self.writes
        );
        match &self.inputs {
            None => format!("check {sample}"),
            Some((prior, after)) => format!("checkInputs {sample} {prior:?} {after:?}"),
        }
    }
}

pub(in super::super) fn inputs(g: &Graph, waiting: &HashSet<Id>) {
    SAMPLES.with_borrow_mut(|s| {
        if let Some(samples) = s {
            let mut prior = g.elements.iter().map(|d| d.2).collect::<Vec<_>>();
            prior.sort_unstable();
            let mut after = waiting.iter().copied().collect::<Vec<_>>();
            after.sort_unstable();
            let t = samples.last_mut().unwrap();
            assert!(t.inputs.replace((prior, after)).is_none());
        }
    })
}

// A sign change hides the last field of a product. A predecessor
// cycle with duplicate roots and inherited product bounds makes an
// ordinary search from every exposed position revisit the same edges.
fn fixture() -> Trace {
    let mut g = Graph::default();
    for _ in 0..10 {
        g.literal(Bound::scalar(Base::Int));
    }
    g.insert_product(1, [(Field::Index(0), 2), (Field::Index(1), 3)].into());
    g.required.entry(1).or_default().insert(Field::Index(0));
    g.install_arrow(
        0,
        Arrow {
            input: 1,
            output: 4,
            latent: 0,
        },
    );
    g.insert_list(4, 5);
    g.before.extend(5, [6, 6]);
    g.before.extend(6, [5, 7]);
    g.install_arrow(
        7,
        Arrow {
            input: 9,
            output: 0,
            latent: 0,
        },
    );
    g.product_bounds.insert(6, vec![1, 8]);
    // The first arrow pushes two children while seven roots are still
    // pending. Replay the transition across the inline stack boundary.
    g.mark_interface([0; 8], |_, _| {});
    g.mark_interface([0, 5, 0, 4], |_, _| {});
    let t = SAMPLES.with_borrow_mut(|s| s.as_mut().unwrap().pop().unwrap());
    for p in [(1, true), (1, false), (2, false), (3, true), (8, true)] {
        assert!(t.sent.contains(&p), "{p:?} {:?}", t.sent);
    }
    for p in [(3, false), (7, true), (9, false)] {
        assert!(!t.sent.contains(&p));
    }
    t
}

#[test]
fn check_sparse_interface() {
    // LibraryCache stores the closed interfaces on the prelude. A
    // neighbouring test may already have filled the shared cache,
    // removing the library's input waves from this thread's log.
    let prelude = Prelude::load_standard().unwrap();
    SAMPLES.with_borrow_mut(|s| *s = Some(Vec::new()));
    for code in [
        "our dup x=(x,x)\ndup 2",
        "our call (x,y) = x y\ncall (\\x -> x, 1)",
        "our take r = r.x\ntake {x:1,y:true,}",
        "our ask f x=f x\nask (\\x -> x+1) 3",
        "my id x=x\nmy render (x:list _)=x.debug\nour p=id render\np [1]",
        "our pair {a=1} x=(a,x)\npair(2,a=true)",
        "our first (xs:list int) = xs[0]\nfirst [1,2]",
        // A range has a concrete scalar traversal. It must still ask
        // for the waiting set before committing the item's lower bound.
        "our total n = (0..<n).fold 0 (\\s i -> s+i)\ntotal 3",
        "our render (xs:list _) = (xs.debug, (if true: xs[0] else: 1).debug)\nrender [2]",
        "our callback (f,x) = (f x, x.debug)\ncallback (\\a -> a,2)",
    ] {
        assert!(
            prelude.compile_script(code.to_owned().into()).is_ok(),
            "{code}"
        );
    }
    let example = fixture();
    // One root with enough ports for a non-empty sparse phase.
    let mut g = Graph::default();
    for _ in 0..44 {
        g.literal(Bound::scalar(Base::Int));
    }
    g.insert_list(0, 1);
    g.mark_interface([0], |_, _| {});
    g.insert_list(1, 2);
    g.insert_list(2, 0);
    g.mark_interface([0], |_, _| {});
    let promoted = SAMPLES.with_borrow_mut(|s| s.as_mut().unwrap().pop().unwrap());
    let small = SAMPLES.with_borrow_mut(|s| s.as_mut().unwrap().pop().unwrap());
    assert_eq!(
        (small.writes, promoted.writes, example.writes),
        (0, 135, 30)
    );
    let runs = SAMPLES.with_borrow_mut(|s| s.take().unwrap());
    let scripts = runs.iter().map(Trace::replay).collect::<BTreeSet<_>>();
    let first = runs
        .iter()
        .find(|t| t.inputs.as_ref().is_some_and(|(_, xs)| !xs.is_empty()))
        .expect("a real dictionary wave with a nonempty waiting set");
    let distinct = scripts.len();
    let count = scripts
        .iter()
        .filter(|s| s.starts_with("checkInputs"))
        .count();
    assert!(distinct >= 10 && count > 0);
    eprintln!(
        "sparse: {} calls, {distinct} distinct, {count} with input sets",
        runs.len()
    );
    let Some(path) = std::env::var_os("YULANG_SPARSE_REPORT") else {
        return;
    };
    let mut out = String::from(
        "import Yulang.ExposureTrial\nopen Yulang.UnifiedInference.SccProjection.Exposure.Sparse\n",
    );
    for s in scripts
        .into_iter()
        .chain([example.replay(), small.replay(), promoted.replay()])
    {
        out += &format!("example : {s} = true := by decide +kernel\n");
    }
    let mut reject = |src: &Trace, alter: fn(&mut Trace)| {
        let mut t = src.clone();
        alter(&mut t);
        out += &format!("example : {} = false := by decide +kernel\n", t.replay());
    };
    reject(&example, |t| t.popped += 1);
    reject(&small, |t| t.writes = 132);
    reject(&promoted, |t| t.writes -= 1);
    reject(&example, |t| t.writes = 0);
    reject(&example, |t| t.skip = true);
    reject(&example, |t| t.roots.push(10));
    reject(&example, |t| t.roots.reverse());
    reject(&example, |t| t.trace.swap(1, 2));
    reject(&example, |t| t.trace.retain(|k| k % 3 != 2));
    reject(&example, |t| t.sent[0].1 = !t.sent[0].1);
    reject(&example, |t| t.sent.push((7, true)));
    reject(first, |t| t.inputs.as_mut().unwrap().1.clear());
    reject(first, |t| t.inputs.as_mut().unwrap().1.push(usize::MAX));
    std::fs::write(path, out).unwrap();
}
