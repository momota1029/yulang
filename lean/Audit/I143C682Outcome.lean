import Audit.I143C682Default

/-! An outcome-level audit, separating certificate truth, nonempty
inference, and a model-equivalent pending result. -/
namespace Yulang.I143.C682.OutcomeAudit

open Yulang.I141.C675 (Alternative Outcome)
open Yulang.I142.C677 (Input Declarative)
open CommonEffectRequestGeneration (Computation)
open Yulang.Core.PresenceGeneration (extend)

theorem some_alternative {s : Nat} (o : Outcome s) (a : Alternative s)
    (m : a ∈ o.alternatives) : ∃ as, o = .inferred as ∧ as ≠ [] := by
  cases o with
  | inferred as => exact ⟨as,rfl,fun h => List.not_mem_nil (h ▸ m)⟩
  | malformedDeclarations | rejected | deferred => exact False.elim (List.not_mem_nil m)

theorem nested_inferred {s : Nat} (i : Input s) (ok : NestedResume.check i = true)
    (out : Computation) (typed : Declarative i out) :
    ∃ as, NestedResume.resume i = .inferred as ∧ as ≠ [] := by
  obtain ⟨a,m,_,_,_⟩ := NestedResume.readback i ok out typed
  exact some_alternative _ a m

theorem default_inferred {s : Nat} (i : Input s) (ok : DefaultResume.check i = true)
    (out : Computation) (typed : Declarative i out) :
    ∃ as, DefaultResume.resume i = .inferred as ∧ as ≠ [] := by
  obtain ⟨a,m,_,_,_⟩ := DefaultResume.readback i ok out typed
  exact some_alternative _ a m

set_option maxHeartbeats 0 in
set_option maxRecDepth 250000 in
set_option cbv.maxSteps 1800000 in
theorem closed_pending : (DefaultResume.resume DefaultAudit.nextBoundary).residual.isSome = true := by cbv

theorem actual_closed_residual :
    ∃ f, DefaultResume.resume DefaultAudit.nextBoundary = .deferred f ∧
      ∀ out, f.Holds (extend Empty.elim out) ↔ Declarative DefaultAudit.nextBoundary out := by
  cases h : DefaultResume.resume DefaultAudit.nextBoundary with
  | deferred f => exact ⟨f,rfl,DefaultResume.pending_exact _ f h⟩
  | inferred | malformedDeclarations | rejected =>
    have e := closed_pending
    simp only [h,Outcome.residual,Option.isSome_none] at e
    contradiction

end Yulang.I143.C682.OutcomeAudit

#print axioms Yulang.I143.C682.OutcomeAudit.some_alternative
#print axioms Yulang.I143.C682.OutcomeAudit.nested_inferred
#print axioms Yulang.I143.C682.OutcomeAudit.default_inferred
#print axioms Yulang.I143.C682.OutcomeAudit.closed_pending
#print axioms Yulang.I143.C682.OutcomeAudit.actual_closed_residual
