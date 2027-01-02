/// Offline diagnostic only. Compare occurrences separately, leaving a
/// record of changes in sharing between physically addressed slots.
pub(super) fn plan(old: Option<&Tape>, now: &Mark) -> Plan {
    let mut p = Plan::default();
    let Some(old) = old else { return p };
    p.prior = Some(old.id);
    if old.error.is_some() {
        p.error = Some("previous");
        return p;
    }
    let a = &old.begin;
    let mut forward = HashMap::new();
    let mut backward = HashMap::new();
    let mut observed = HashSet::new();
    let mut slots = HashSet::new();
    for (k, atom) in old.atoms.iter().enumerate() {
        let (Atom::Read(i) | Atom::Write(i)) = *atom else {
            continue;
        };
        if i >= a.cell {
            continue;
        }
        let found = if let Some(names) = a.env.slots.get(&i) {
            if matches!(atom, Atom::Write(_)) {
                p.writes
                    .extend(names.iter().map(|s| s.replace([' ', '|'], "_")));
            }
            external(a, now, i)
        } else {
            if slots.insert(i) {
                p.fixed += 1
            }
            let owners = || a.scratch_pool.iter().filter(|s| s.contains(i));
            let mut emitted = owners().filter(|s| old.origins.get(&k) == Some(&s.input));
            let address = |s: &Shared| {
                if a.env.slots.keys().any(|&slot| s.contains(slot)) {
                    return Err("old-alias");
                }
                s.target(now).map(|j| j + (i - s.input))
            };
            match emitted.next() {
                None => Err("untraced"),
                Some(_) if emitted.next().is_some() => Err("duplicate"),
                Some(s) => {
                    if observed.insert((i, s.input)) {
                        *p.owners
                            .entry(u32::from(s.node.text_range().start()).to_string())
                            .or_default() += 1;
                    }
                    let target = address(s);
                    if owners().count() > 1 {
                        p.overlap.insert(i);
                        if owners().any(|x| address(x) != target) {
                            p.disagree.insert(i);
                        }
                    }
                    target
                }
            }
        };
        let j = match found {
            Ok(j) if j < now.cell => j,
            Ok(_) => {
                p.error.get_or_insert("range");
                continue;
            }
            Err(e) => {
                p.error.get_or_insert(e);
                continue;
            }
        };
        if let Some(before) = forward.insert(i, j) {
            if before != j {
                p.split.insert(i);
            }
        } else if !a.env.slots.contains_key(&i) {
            p.mapped += 1;
            p.shifted += usize::from(j != i);
        }
        if backward.insert(j, i).is_some_and(|prior| prior != i) {
            p.merge.insert(j);
        }
        p.map.insert(k, j);
    }
    p
}
