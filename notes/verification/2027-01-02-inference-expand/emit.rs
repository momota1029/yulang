// Inserted in script/effects/emit.rs. The standard routine owns both
// operation lists and the retry label. Re-read IDs at this installation.
struct LoopPlan {
    first: usize,
    end: usize,
    owner: usize,
    pc: usize,
    ops: smallvec::SmallVec<[usize; 2]>,
}

impl Driver<'_> {
    fn loop_plan(
        &self,
        local: &Env,
        spec: &Template,
        region: &Action,
        which: usize,
    ) -> Option<LoopPlan> {
        let names: &[_] = if which == 0 {
            if !matches!(local.get("'retry"),Some(Data::Label(labels::Label::Retry(i))) if *i==region.owner)
            {
                return None;
            }
            &["next", "redo"]
        } else {
            &["last"]
        };
        let ops = &spec.arms.operations;
        let family = self.loops.as_ref()?;
        if ops.len() != names.len() || spec.arms.values.len() != 1 {
            return None;
        }
        for ((id, arm, k), name) in ops.iter().zip(names) {
            if k != "_" || arm.guard.is_some() || family.operation(name)?.0 != *id {
                return None;
            }
        }
        Some(LoopPlan {
            first: region.first,
            end: self.cells.len(),
            owner: region.owner,
            pc: self.steps.len(),
            ops: ops.iter().map(|(id, _, _)| *id).collect(),
        })
    }

    fn install_plan(&mut self, p: &LoopPlan) {
        let owner = p.owner;
        self.effects.active.pop();
        self.effects.parents.remove(&owner);
        self.effects.routes.entry(owner).or_default();
        self.emit_control(Control::Yield(owner));
        self.emit_control(Control::Finish {
            owner,
            result: None,
        });
        let mut clauses = Vec::with_capacity(p.ops.len());
        for (i, &operation) in p.ops.iter().enumerate() {
            clauses.push(Clause {
                operation,
                payload: None,
                entry: self.steps.len(),
            });
            if i == 1 {
                self.steps.push(Step::Jump(owner));
            } else {
                self.emit_control(Control::Finish {
                    owner,
                    result: None,
                });
            }
        }
        let mut code = Code {
            collect: None,
            snapshot: true,
            first: p.first,
            body_end: p.end,
            initial: Box::default(),
            limit: p.end,
            extent: p.end,
            value: None,
            out: None,
            after: self.steps.len(),
            clauses,
        };
        code.snapshot = !code.tail_only(owner, &self.steps);
        self.steps[owner] = Step::Handler(Box::new(Control::Enter(code)));
    }

    // The audit mode always uses the ordinary emitter, then checks the plan
    // against its actual output at every eligible site.
    fn audit_plan(&self, p: &LoopPlan, result: &Data, start: usize) {
        let owner = p.owner;
        assert!(matches!(result,Data::Tuple(t) if t.is_empty()));
        assert_eq!(self.effects.pending(), start);
        assert_eq!(self.cells.len(), p.end);
        assert_eq!(self.steps.len(), p.pc + 2 + p.ops.len());
        let control = |i: usize| match &self.steps[i] {
            Step::Handler(h) => h.as_ref(),
            _ => panic!("expected handler at {i}"),
        };
        let Control::Enter(c) = control(owner) else {
            panic!()
        };
        assert_eq!(
            (c.first, c.body_end, c.limit, c.extent, c.after),
            (p.first, p.end, p.end, p.end, self.steps.len())
        );
        assert!(
            c.collect.is_none() && c.initial.is_empty() && c.value.is_none() && c.out.is_none()
        );
        assert_eq!(c.snapshot, !c.tail_only(owner, &self.steps));
        assert!(matches!(control(p.pc),Control::Yield(id) if *id==owner));
        let finish =
            |i| assert!(matches!(control(i),Control::Finish{owner:id,result:None} if *id==owner));
        finish(p.pc + 1);
        assert_eq!(c.clauses.len(), p.ops.len());
        for (i, (&op, clause)) in p.ops.iter().zip(&c.clauses).enumerate() {
            let pc = p.pc + 2 + i;
            assert_eq!(
                (clause.operation, clause.payload, clause.entry),
                (op, None, pc)
            );
            if i == 1 {
                assert!(matches!(&self.steps[pc], Step::Jump(j) if *j==owner))
            } else {
                finish(pc)
            }
        }
    }
}
