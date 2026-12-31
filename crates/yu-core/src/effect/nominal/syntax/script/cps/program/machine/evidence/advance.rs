//! A normal for-loop return can re-enter the same delimiter position.
//! A new installation identity is still required on every iteration.
use super::*;

impl Program {
    // Recognize the control flow, independently of what happened in
    // the body or whether a resumed packet moved it to another frame.
    pub(in super::super) fn loop_step(&self, pc: usize) -> Option<(u32, Src, usize, usize)> {
        let &[
            Instr::Binary(pos, Arithmetic::Add, Src::Local(src), Src::Small(1)),
            Instr::Jump(step),
            ..,
        ] = self.code.get(pc..)?
        else {
            return None;
        };
        let Instr::Step(item, seq, Src::Local(index), exit) = *self.code.get(step)? else {
            return None;
        };
        (pos == src && pos == index && pos.checked_add(1)? == item && pc + 2 == exit)
            .then_some((pos, seq, step, exit))
    }
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(in super::super) fn advance_range(&mut self) -> Option<()> {
        let Mark::Handler {
            at,
            width,
            table,
            installation,
            loop_retries: 0,
        } = self.marks.last_mut()?
        else {
            return None;
        };
        let normal = self.p.handlers[*table].normal;
        let (pos, Src::Local(seq), step, _) = self.p.loop_step(normal)? else {
            return None;
        };
        if at.base != self.base
            || at.calls != self.calls.len()
            || at.used != self.used
            || seq >= pos
            || pos.checked_add(2)? != *width
            || !matches!(self.p.code.get(step + 1), Some(Instr::Enter(t, w)) if t == table && w == width)
        {
            return None;
        }
        let index = self.base + pos as usize;
        let &V::Small(i) = self.regs.get(index)? else {
            return None;
        };
        let next = i.checked_add(1)?;
        let range @ V::Range(_) = self.regs.get(self.base + seq as usize)? else {
            return None;
        };
        let item = range.step(usize::try_from(next).ok()?).ok()??;

        // No operation can inspect the columns between Leave and Enter.
        // The same arms would push back exactly the positions just popped.
        // The increment discards the old item and all body temporaries.
        self.serial = self.serial.checked_add(1)?;
        *installation = self.serial;
        self.regs.truncate(index);
        self.regs.push(V::Small(next));
        self.regs.push(item);
        self.pc = step + 2;
        #[cfg(test)]
        {
            self.report.range_advances += 1;
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(src: &str, expected: &str, advances: usize) {
        let lib = Prelude::standard().unwrap();
        let (script, p) = lib.compile_cps_at(src.into(), None).unwrap();
        let mut reference = Vec::new();
        script
            .run_with_host(&mut reference, 128, Host::Preview)
            .unwrap();
        assert_eq!(reference, expected.as_bytes());
        let (out, report) = p.evaluate_ssa(128).unwrap();
        assert_eq!(out, reference);
        assert_eq!(report.range_advances, advances, "{src}");
        for depth in [0, 1, 2, 128] {
            assert_eq!(p.run(depth), p.observe(depth).map(|x| x.0));
        }
    }

    #[test]
    fn only_another_item_can_reuse_the_handler_position() {
        check("for i in 2..<2: say i\nsay 9", "9\n", 0);
        check("for i in 2..2: say i\nsay 9", "2\n9\n", 0);
        check("for i in 2..5: say i\nsay 9", "2\n3\n4\n5\n9\n", 3);
        check(
            "for i in 9223372036854775806..9223372036854775808: say i",
            "9223372036854775806\n9223372036854775807\n9223372036854775808\n",
            2,
        );
    }

    #[test]
    fn labels_keep_the_current_iteration_through_next_and_last() {
        check(
            r"my $s = 0
for 'outer i in 0..<7:
    if i == 2: next 'outer
    if i == 4: last 'outer
    &s = $s+i
    say i
say $s",
            "0\n1\n3\n4\n",
            3,
        );
    }

    #[test]
    fn two_resumptions_advance_their_own_copy_of_the_loop() {
        check(
            r"act ask:
    our get: () -> int
my choose (f:[ask] _) = catch f:
    ask::get (), k -> choose (k 10) + choose (k 20)
    x -> x
say: choose:
    my $n = 0
    for i in 0..<5:
        if i == 2: &n = ask::get ()
        say i
    $n",
            "0\n1\n2\n3\n4\n2\n3\n4\n30\n",
            6,
        );
    }

    #[test]
    fn old_labels_do_not_address_the_new_installation() {
        let src = "for 'outer i in 0..<6:\n    if i == 3: last 'outer\n    say i";
        let p = Prelude::standard()
            .unwrap()
            .compile_cps_program_at(src.into(), None)
            .unwrap();
        let mut report = Report::default();
        let mut previous = Vec::new();
        let out = execute_with::<false>(&p.0, 128, &mut report, None, false, |m| {
            if matches!(m.p.code[m.pc], Instr::Label(_)) {
                let Some(Mark::Handler {
                    installation,
                    table,
                    ..
                }) = m.marks.last()
                else {
                    panic!("label without a handler");
                };
                for arm in &m.p.handlers[*table].arms {
                    let column = &m.columns[arm.operation];
                    assert_eq!(column.len(), 1);
                    let mark = &m.marks[m.positions[column[0]]];
                    assert!(matches!(mark, Mark::Handler { installation: live, .. }
                        if live == installation && !previous.contains(live)));
                }
                previous.push(*installation);
            }
            true
        })
        .unwrap();
        assert_eq!(out, b"0\n1\n2\n");
        assert_eq!(previous.len(), 4);
        assert_eq!(report.range_advances, 3);
    }
}
