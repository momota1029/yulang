use std::collections::HashSet;
use yu_core::method::block::{Head, Member, Snapshot};
use yu_core::method::{Direct, Scope, Selection::*, Slot, Target, parents};

fn scope() -> Scope {
    Scope {
        roles: vec![],
        role_methods: [((2, 10), 82), ((3, 10), 83)].into(),
        effect_methods: [((7, 10), 91), ((8, 10), 91)].into(),
    }
}

#[test]
fn same_parent_counts_once_even_when_other_parents_share_the_declaration() {
    let s = scope();
    assert_eq!(s.resolve(10, None, [7, 7]), Unique(Target::Effect(7, 91)));
    assert_eq!(s.resolve(10, None, [7, 8]), Ambiguous);
    assert_eq!(s.resolve(10, None, [8, 7, 8]), Ambiguous);
    assert_eq!(s.resolve(11, None, [7]), Unique(Target::RequireField));
    assert_eq!(s.resolve(11, Some(&[]), [7]), Missing);
}

#[test]
fn an_earlier_match_or_ambiguity_skips_all_row_reads() {
    let unread = || std::iter::from_fn(|| panic!("row must stay unobserved"));
    let mut s = scope();
    s.roles = vec![2, 2];
    assert_eq!(s.resolve(10, None, unread()), Unique(Target::Role(2, 82)));
    s.roles.push(3);
    assert_eq!(s.resolve(10, None, unread()), Ambiguous);
    let field = Direct::Field;
    assert_eq!(
        s.resolve(10, Some(&[field]), unread()),
        Unique(Target::Direct(field))
    );
    assert_eq!(
        s.resolve(10, Some(&[field, Direct::Member(2, 1)]), unread()),
        Ambiguous
    );
}

#[test]
fn positions_compare_every_signed_coordinate_in_each_remaining_slot() {
    let mut slots = [
        Slot {
            parent: 7,
            site: [0, -1],
            occurrences: vec![[0, 0], [0, -1], [0, -1]],
        },
        Slot {
            parent: 8,
            site: [1, 0],
            occurrences: vec![[0, 0], [-1, 0]],
        },
    ];
    assert_eq!(
        scope().resolve(10, None, parents(&slots)),
        Unique(Target::Effect(7, 91))
    );
    slots[0].occurrences.clear();
    assert_eq!(scope().resolve(10, Some(&[]), parents(&slots)), Missing);
    slots[1].occurrences.push([1, 0]);
    assert_eq!(
        scope().resolve(10, None, parents(&slots)),
        Unique(Target::Effect(8, 91))
    );
}

#[test]
fn recursive_block_checks_an_annotation_after_propagation_and_retains_open_tails() {
    let mut members = [
        Member {
            name: 10,
            heads: vec![Head::Tail(8)],
            calls: vec![20],
            annotation: Some(HashSet::new()),
        },
        Member {
            name: 20,
            heads: vec![Head::Known(7)],
            calls: vec![10],
            annotation: None,
        },
    ];
    assert!(Snapshot::finish(&members).is_none());
    members[0].annotation = Some([7].into());
    let result = Snapshot::finish(&members).unwrap();
    assert_eq!(
        result.resolve(10, &scope(), 10, None),
        Unique(Target::Effect(7, 91))
    );
    assert!(result.heads(20).any(|h| h == Head::Tail(8)));
    members[1].heads.clear();
    let empty = Snapshot::finish(&members).unwrap();
    assert_eq!(
        empty.resolve(10, &scope(), 10, None),
        Unique(Target::RequireField)
    );
}

#[test]
fn large_cycle_does_not_depend_on_the_call_stack_or_an_iteration_limit() {
    let n = 16384;
    let mut members: Vec<_> = (0..n)
        .map(|i| Member {
            name: i,
            heads: vec![],
            calls: vec![(i + 1) % n],
            annotation: None,
        })
        .collect();
    members.last_mut().unwrap().heads.push(Head::Known(7));
    let result = Snapshot::finish(&members).unwrap();
    assert!(
        members
            .iter()
            .all(|m| result.heads(m.name).eq([Head::Known(7)]))
    );
}
