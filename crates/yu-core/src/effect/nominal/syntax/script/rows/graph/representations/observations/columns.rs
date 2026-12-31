use super::*;
use symbolic::Columns;

#[test]
fn all_three_port_graphs_keep_positive_and_negative_bits() {
    for graph in 0..512 {
        let rows: Vec<_> = (0..3)
            .map(|i| (0..3).filter(|j| graph & (1 << (i * 3 + j)) != 0).collect())
            .collect();
        let after = outgoing(&rows);
        let columns = Columns::fresh();
        let body = Table::propagate(&after, |i| Flags([2, 0, 4][i]));
        // Initialize with all sources. Later calls can remove any of them.
        for k in (0..16).rev() {
            let facts = [
                (2, Flags(k)),
                (0, Flags(k)),
                (2, Flags(k & 2)),
                (1, Flags(k)),
            ];
            let check = |facts: &[(Id, Flags)]| {
                let extra = columns
                    .interpret(&after, &body, facts.iter().copied())
                    .unwrap();
                let expected = Table::receive(&after, std::iter::empty(), facts.iter().copied());
                for i in 0..3 {
                    assert_eq!(
                        body.flags(i).add(extra.flags(i)),
                        body.flags(i).add(expected.flags(i))
                    );
                }
                let links = [(0, 9), (0, 8), (2, 8), (1, 3)];
                assert_eq!(
                    body.transmit(Some(&extra), &links),
                    body.transmit(Some(&Incoming::Dense(expected)), &links)
                );
            };
            check(&facts);
            check(&[(1, Flags(2)), (0, Flags(k)), (1, Flags(k)), (0, Flags(1))]);
            check(&[(2, Flags(k))]);
        }
    }
}

#[test]
fn restored_body_is_not_assumed_closed() {
    let after = outgoing(&[vec![1], vec![]]);
    let body = Table(vec![Flags(2), Flags(0)]);
    let extra = Columns::default()
        .interpret(&after, &body, [(0, Flags(2))].into_iter())
        .unwrap();
    assert_eq!(extra.flags(1), Flags(2));
}

#[test]
fn a_long_chain_uses_one_basis_and_skips_redundant_inputs() {
    let n = 4096;
    let mut rows = vec![Vec::new(); n];
    for (i, row) in rows[..n - 1].iter_mut().enumerate() {
        row.push(i + 1);
    }
    let after = outgoing(&rows);
    let body = Table::propagate(&after, |i| Flags(u8::from(i == 1)));
    let columns = Columns::fresh();
    let receive = |facts: &[(Id, Flags)]| columns.interpret(&after, &body, facts.iter().copied());
    assert!(matches!(receive(&[(2, Flags(1))]), Some(Incoming::Empty)));
    assert!(
        receive(&[
            (0, Flags(2)),
            (1, Flags(2)),
            (2, Flags(2)),
            (3, Flags(2)),
            (4, Flags(2))
        ])
        .is_none()
    );
    let Some(Incoming::Named(first, _)) =
        receive(&[(0, Flags(1)), (4, Flags(2)), (5, Flags(4)), (6, Flags(8))])
    else {
        panic!()
    };
    assert!(receive(&[(3, Flags(2))]).is_none());
    for k in 0..n {
        let extra = receive(&[(4, Flags(2)), (0, Flags(4))]).unwrap();
        assert_eq!(extra.flags(k), Flags(if k < 4 { 4 } else { 6 }));
        assert!(matches!(extra, Incoming::Named(other,_) if Arc::ptr_eq(&first,&other)));
    }
}
