use super::*;

fn single(ops: &[Op], outputs: &[Id]) -> Plan {
    Plan {
        memory: 1,
        nodes: ops
            .iter()
            .copied()
            .map(|op| Node {
                kind: Kind::Int,
                op,
            })
            .collect(),
        outputs: outputs.to_vec(),
        ..Plan::default()
    }
}

fn buffer(seed: &[i64], n: usize) -> memory::Buffer {
    let input = V::packed(Base::Int, seed.to_vec(), None);
    memory::Array {
        offset: 0,
        writes: 1,
        pushes: 1,
    }
    .bind(&input, n, &mut 16384, false)
    .unwrap()
}

#[test]
fn the_same_read_can_select_the_new_word_or_the_old_prefix() {
    use Op::*;
    let plan = single(
        &[
            Index,
            Input(0),
            Constant(1),
            State(0),
            Peek(0, 0),
            Binary(Arithmetic::Add, 4, 2),
            Push(0, 5),
            Binary(Arithmetic::Add, 1, 0),
            Peek(0, 7),
        ],
        &[8],
    );
    let p = prepare(&plan).unwrap();
    let mut values = [0; 256];
    values[..p.initial.len()].copy_from_slice(&p.initial);
    for (shift, expected) in [(2, 12), (1, 4), (0, 11)] {
        let mut m = buffer(&[2, 10], 4);
        let mut state = [0];
        values[1] = shift;
        let block = Append::bind(&plan, &p, &values, 0, m.len()).unwrap();
        block.run(0, 4, &mut values, &mut state, &mut m).unwrap();
        assert_eq!(m.words, [2, 10, 3, 11, 4, 12]);
        assert_eq!(state, [expected]);
    }
    for shift in [-1, 3] {
        values[1] = shift;
        assert!(Append::bind(&plan, &p, &values, 0, 2).is_none());
    }
}

#[test]
fn count_both_versions_and_move_the_registers_in_parallel() {
    use Op::*;
    let plan = single(
        &[
            Index,
            State(0),
            State(1),
            State(2),
            State(3),
            Size(0),
            Push(0, 1),
            Size(0),
        ],
        &[2, 1, 5, 7],
    );
    let p = prepare(&plan).unwrap();
    let mut m = buffer(&[1], 4097);
    let mut state = [10, 20, 0, 0];
    let block = Append::bind(&plan, &p, &p.initial, 0, m.len()).unwrap();
    let mut bank = [0; 256];
    assert!(block.run(0, 4098, &mut bank, &mut state, &mut m).is_none());
    assert_eq!(m.words, [1]);
    block.run(0, 4097, &mut bank, &mut state, &mut m).unwrap();
    assert_eq!(state, [20, 10, 4097, 4098]);
    assert_eq!(&m.words[4096..], &[20, 10]);
}

#[test]
fn missing_or_multiple_updates_and_unproven_reads_decline() {
    use Op::*;
    for ops in [
        vec![Index, Peek(0, 0), Push(0, 1)],
        vec![Index, Push(0, 0), Push(0, 0)],
        vec![Index, Push(0, 0), Write(0, 0, 0)],
        vec![Index, Push(0, 0), Size(0), Peek(0, 2)],
        vec![Index, Push(0, 0), Binary(Arithmetic::Add, 0, 0), Peek(0, 2)],
        vec![Index, Push(0, 0), Peek(0, 0), Peek(0, 2)],
        vec![Index, Constant(0), Peek(0, 1)],
    ] {
        let plan = single(&ops, &[]);
        let p = prepare(&plan).unwrap();
        assert!(Append::bind(&plan, &p, &p.initial, 1, 1).is_none());
    }
}
