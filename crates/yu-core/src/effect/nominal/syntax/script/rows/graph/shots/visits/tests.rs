use super::super::Visit;
use super::*;

fn graph(n: usize) -> Graph {
    let mut g = Graph::default();
    for _ in 0..n {
        g.row();
    }
    g.shots = Some(Box::default());
    g
}

fn emit(g: &mut Graph, row: Id, op: u64) {
    g.emit(
        Operation {
            parent: 1,
            op,
            name: "op".into(),
        },
        row,
    );
}

fn visit(g: &mut Graph, action: Id, gate: Id, op: u64) {
    g.shots.as_mut().unwrap().visits.push(Visit {
        action,
        gate,
        plan: Arc::new(Replay {
            multi: Vec::new(),
            enter: vec![(1, op)],
        }),
    });
}

// Cold fixed point. All groups see the same snapshot in each round.
fn cold(g: &mut Graph) -> usize {
    let shots = g.shots.as_ref().unwrap();
    let mut groups = HashMap::<&[Key], Vec<(Id, Id)>>::new();
    for visit in &shots.visits {
        groups
            .entry(&visit.plan.enter)
            .or_default()
            .push((visit.action, visit.gate));
    }
    let mut scans = 0;
    loop {
        let mut added = Vec::new();
        for (keys, sites) in &groups {
            if sites.iter().all(|(_, gate)| g.repeated.contains(gate)) {
                continue;
            }
            scans += 1;
            let counts = g.visit_counts(keys, &shots.aliases);
            for &(action, gate) in sites {
                if counts.values[action] == 2 && !g.repeated.contains(&gate) {
                    added.push(gate);
                }
            }
        }
        if added.is_empty() {
            return scans;
        }
        g.repeated.extend(added);
    }
}

#[test]
fn a_gate_chain_needs_only_one_initial_count() {
    let mut g = graph(97);
    emit(&mut g, 0, 0);
    for i in 0..96 {
        emit(&mut g, i, 0);
        visit(&mut g, i, i + 1, 0);
    }
    let mut waves = Waves::default();
    waves.seed(&g, g.shots.as_ref().unwrap());
    let actual = waves.close(&g);
    assert_eq!(actual.len(), 96);
    assert_eq!(waves.counts, 1);
    assert_eq!(waves.pulses, 95);
    assert_eq!(cold(&mut g), 96);
    assert_eq!(g.repeated, actual.into_iter().collect());
}

#[test]
fn delta_and_cold_agree_on_cyclic_addition_choices_and_gates_shared_by_groups() {
    for bits in 0..512 {
        for choice in [false, true] {
            let mut g = graph(4);
            for i in 0..3 {
                g.rows
                    .extend(i, (0..3).filter(|&j| bits & (1 << (i * 3 + j)) != 0));
                if choice {
                    g.choices.insert(i);
                }
            }
            if bits % 3 == 0 {
                g.shots.as_mut().unwrap().duplicate.insert((1, 2));
            }
            if bits % 5 == 0 {
                g.repeated.insert(0);
            }
            if bits % 7 == 0 {
                g.next = g.route_successors();
            }
            emit(&mut g, 0, 0);
            emit(&mut g, 1, 1);
            emit(&mut g, 2, 1);
            emit(&mut g, 3, 2);
            emit(&mut g, 3, 2);
            visit(&mut g, 3, 0, 2);
            visit(&mut g, 1, 2, 0);
            visit(&mut g, 0, 1, 1);
            visit(&mut g, 2, 1, 0);
            visit(&mut g, 2, 3, 1);
            let before = g.repeated.clone();
            cold(&mut g);
            let expected = std::mem::replace(&mut g.repeated, before);
            g.resolve_visits();
            assert_eq!(g.repeated, expected, "bits={bits}, choice={choice}");
        }
    }
}

#[test]
fn a_mark_does_not_create_a_request_or_cross_a_duplicate_shot() {
    let mut g = graph(7);
    emit(&mut g, 0, 0);
    emit(&mut g, 0, 0);
    emit(&mut g, 1, 1);
    emit(&mut g, 2, 1);
    g.include(1, 2);
    g.shots.as_mut().unwrap().duplicate.insert((1, 2));
    visit(&mut g, 0, 1, 0);
    visit(&mut g, 1, 3, 0);
    visit(&mut g, 2, 4, 1);
    visit(&mut g, 1, 5, 1);
    visit(&mut g, 5, 6, 1);
    g.resolve_visits();
    assert_eq!(g.repeated, HashSet::from([1, 5]));
}
