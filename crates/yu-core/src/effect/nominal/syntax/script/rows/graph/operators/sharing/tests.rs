use super::*;

fn compare(mut g: Graph, live: impl Fn(Id) -> bool) {
    let mut old = g.clone();
    let mut upper = UpperDelta(Some(Vec::new()));
    let mut other = UpperDelta(Some(Vec::new()));
    old.group_aliased(&live, &mut upper, &mut ());
    if repeated(&g.operators) {
        g.group_operators(&live, &mut other, &mut ());
    }
    assert_eq!(g.operators, old.operators);
    assert_eq!(upper.0, other.0);
    for i in 0..g.ports.len() {
        assert_eq!(g.before[i], old.before[i]);
        assert_eq!(g.ports[i].dividing(), old.ports[i].dividing());
        assert_eq!(
            format!("{:?}", g.operator_sites.get(&i)),
            format!("{:?}", old.operator_sites.get(&i))
        );
    }
}

#[test]
fn independent_roles_match_general_partition_with_cycles_and_dead_suppliers() {
    let roles = [
        Arithmetic::Add,
        Arithmetic::Sub,
        Arithmetic::Mul,
        Arithmetic::Div,
        Arithmetic::Eq,
    ];
    let mut seed = 42u64;
    let mut next = |limit: usize| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        (seed >> 32) as usize % limit
    };
    for iteration in 0..768 {
        let mut g = Graph::default();
        let mut alive = [true; 16];
        for active in &mut alive {
            let i = g.port();
            *active = next(4) != 0;
            if next(2) == 0 {
                g.require(i, Bound::scalar(Base::Float));
            }
        }
        for _ in 0..next(42) {
            g.before.push(next(16), next(16));
        }
        let mut chosen = [None; 16];
        for index in 0..2 + next(15) {
            let c = next(16);
            let o = next(16);
            let mut op = roles[next(roles.len())];
            if iteration % 4 != 0 {
                op = *chosen[c].get_or_insert(op);
            }
            alive[c] = true;
            alive[o] = true;
            g.request(c, o, op);
            g.operator_sites
                .edit()
                .entry(c)
                .or_default()
                .push(arithmetic::Site::Operation(index as u32));
        }
        compare(g, |i| alive[i]);
    }
}

fn divisions(levels: usize) -> Graph {
    let mut g = Graph::default();
    let mut endpoints = [g.port(); 2];
    for _ in 0..levels {
        for v in &mut endpoints {
            let c = g.port();
            let out = g.port();
            g.before.push(c, *v);
            g.request(c, out, Arithmetic::Div);
            *v = out;
        }
    }
    g
}

#[test]
fn a_new_division_output_restarts_only_the_affected_paths() {
    for depth in [1, 2, 8, 32, 64] {
        compare(divisions(depth), |_| true);
    }
    for depth in [8, 128, 2048] {
        let mut g = divisions(depth);
        let mut sharing = Sharing::seed(&g).unwrap();
        sharing.run(&mut g, &|_| true, &mut UpperDelta::default(), &mut ());
        assert_eq!(g.operators.len(), depth);
        // Two input edges per level, two carrier links and at most
        // two links between the associated results, all in one role.
        assert_eq!(sharing.visits, 6 * depth - 2);
    }
}

#[test]
fn direct_alias_across_roles_keeps_the_joint_solver() {
    let mut g = divisions(3);
    let (a, b, _) = g.operators[0];
    let (x, y, _) = g.operators[1];
    g.request(a, b, Arithmetic::Add);
    g.request(x, y, Arithmetic::Add);
    assert!(Sharing::seed(&g).is_none());
    compare(g, |_| true);
}
