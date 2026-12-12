import Fresh.EffectShallowReport

/-! Inference to execution, with no supplied result signature. The
    returned table also covers subsequent constraints. -/
namespace Fresh.Effect.Shallow
open Interval Payload
open Twice (Outer)
open Twice.Events (lift)

namespace Query
variable {q : Query} {i : Inputs} {o : Outer} {v : Center.Declarations} {out : Report}

theorem uniform (ok : q.infer i o v = some out) {ρ}
    (adm : Center.Admits v out.solution.table ρ) :
    (q.fill i).Uniform i o v ρ :=
  ((q.fill i).fixed ((q.found ..).mp ok).1 ρ adm).1

theorem answer_type (ok : q.infer i o v = some out) :
    out.solution.result = [.var (q.answer i)] := by
  obtain ⟨_,_,outer⟩ := Option.bind_eq_some_iff.mp ((q.found ..).mp ok).1
  exact Invocation.outer_answer outer

theorem safe (ok : q.infer i o v = some out) :
    ∃ trace : Trace (plan out.code).sites Nat,
      (∀ {h} (target : Mark h) (escape : Escape (plan out.code).sites h Nat)
        (stack : Route.Stack h (Handler (plan out.code).sites h Nat)),
        Route.run applyArm (⟨target,.shallow,embed escape (out.code.arm id)⟩ :: stack)
          (out.code.emit id target) = lift trace) ∧
      ∀ ρ, Center.Admits v out.solution.table ρ → ∀ encode,
        (i.loop.run (home _) i.unit (o.relay encode trace) i.initial).Fits
          (out.remaining o).Has
          (fun z => Center.Le v (token i.kind i.unit z.1) (ρ (q.answer i)) ∧
            Center.Le v (token i.kind i.unit z.2) (ρ out.solution.center)) := by
  obtain ⟨solved,low,m⟩ := (q.found ..).mp ok
  obtain ⟨_,_,outer⟩ := Option.bind_eq_some_iff.mp solved
  obtain ⟨p,c,built,loop,fit⟩ := Invocation.outer_result outer
  have eq : p = out.code := Option.some.inj (built.symm.trans low)
  have ec : c = out.cell := Option.some.inj (loop.symm.trans m)
  subst p c
  refine ⟨run out.code id root Env.empty,?_,?_⟩
  · intro h target escape stack
    rw [Route.run,Binary.caught]
    exact run_lift applyArm stack (run out.code id root Env.empty)
  · rw [Binary.rows_eq] at fit
    exact fit

theorem extend {extra} (ok : q.infer i o v = some out) :
    (∃ ρ, Center.extend v out.solution.table extra = some ρ) ↔
    ∃ ρ, Center.Admits v out.solution.table ρ ∧ Center.Satisfies v extra ρ := by
  obtain ⟨_,_,outer⟩ := Option.bind_eq_some_iff.mp ((q.found ..).mp ok).1
  obtain ⟨j,_,solved⟩ := Outer.job outer
  obtain ⟨problem,table,_,yes,eq⟩ := (j.infer_some ..).mp solved
  rw [eq]
  change (∃ ρ, Center.extend v table extra = some ρ) ↔
    ∃ ρ, Center.Admits v table ρ ∧ Center.Satisfies v extra ρ
  rw [Center.extend_exact yes]
  apply exists_congr
  intro ρ
  rw [Center.table_exact yes]
  exact List.forall_mem_append

end Query
end Fresh.Effect.Shallow
