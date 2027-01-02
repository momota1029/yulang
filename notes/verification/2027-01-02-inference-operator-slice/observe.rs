use super::*;
use std::hint::black_box;
use std::time::Instant;

const REPEAT: usize = 16;

pub(super) fn compare(g: &mut Graph) {
    let mut divs = PortSet::default();
    let mut shared = false;
    for &(_, out, op) in &g.operators {
        if op == Arithmetic::Div && !divs.insert(out) {
            shared = true;
        }
    }
    let saved = shared.then(|| g.before.clone());
    let original = prior::Inputs::new(g);
    let edges = shared.then(|| g.before.edges().collect::<Vec<_>>());
    let restore = |g: &mut Graph| {
        if let Some(before) = &saved {
            g.before = before.clone();
        }
    };
    restore(g);
    let lazy = sparse::Inputs::new(g);
    if let Some(edges) = &edges {
        assert_eq!(&g.before.edges().collect::<Vec<_>>(), edges);
    }
    restore(g);
    let merged = fused::Inputs::new(g);
    if let Some(edges) = &edges {
        assert_eq!(&g.before.edges().collect::<Vec<_>>(), edges);
    }
    let n = g.ports.len();
    assert_eq!(prior::Inputs::bytes(), fused::Inputs::bytes());
    assert_eq!(original.order(), lazy.order());
    assert_eq!(original.order(), merged.order());
    assert_eq!(original.open, lazy.open);
    assert_eq!(original.open, merged.open);
    let mut reached = 0;
    let mut terminal = 0;
    let mut chain = 0;
    for i in 0..n {
        let answer = original.state(i);
        assert_eq!(answer, lazy.state(i));
        assert_eq!(answer, merged.state(i));
        if answer.0 < n {
            assert_eq!(lazy.reached(i), Some(answer.0));
            reached += 1;
            if !divs.contains(&i) {
                terminal += usize::from(g.before[i].is_empty());
                chain += usize::from(g.before[i].len() == 1);
            }
        }
    }
    eprintln!(
        "WORK {:?}",
        [
            n,
            reached,
            terminal,
            chain,
            original.rows(),
            lazy.rows(),
            merged.rows(),
            original.order().len(),
            original.open as usize,
            shared as usize,
            g.arrows.is_empty() as usize,
            (g.projections.is_empty() && g.members.is_empty()) as usize,
            prior::Inputs::bytes()
        ]
    );
    drop((original, lazy, merged));
    restore(g);
    if shared {
        // The second and subsequent division producers append real edges.
        return;
    }
    for sample in 0..4 {
        for turn in 0..3 {
            let v = (sample + turn) % 3;
            let mut times = [0u64; 6];
            macro_rules! bench {
                ($module:ident) => {{
                    let start = Instant::now();
                    for _ in 0..REPEAT {
                        black_box($module::Inputs::new(black_box(&mut *g)));
                    }
                    times[5] = start.elapsed().as_nanos() as u64;
                    for _ in 0..REPEAT {
                        $module::Inputs::phases(black_box(&mut *g), &mut times);
                    }
                }};
            }
            match v {
                0 => bench!(prior),
                1 => bench!(sparse),
                _ => bench!(fused),
            }
            eprintln!("TIME {sample} {v} {times:?}");
        }
    }
}
