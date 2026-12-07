import Yulang.I143NoRigidRecovery678

namespace Yulang.I143.C678.KernelReplay

open Yulang.I142.C677 (infer Input)
open CommonEffectClauseNormalisation (normalise)

private def realCheck : Bool :=
  match infer MixedShape.input with
  | .deferred f =>
    match normalise (ScopedTrial.prepare f) with
    | none => false
    | some clauses => clauses.length == 1 && clauses.all NoRigid.clauseCheck
  | _ => false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- Kernel replay of the actual condition, not native_decide and not an
external certificate injected as an axiom. -/
theorem checkedActual : realCheck = true := by
  cbv

/-- Every declarative result of this one mixed-pair source is represented
by an actual scoped trial alternative, up to computation equivalence. -/
theorem scoped_mixed_all (out : CommonEffectRequestGeneration.Computation)
    (typed : Yulang.I142.C677.Declarative MixedShape.input out) :
    ∃ a ∈ (ScopedTrial.resume MixedShape.input).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out := by
  have checked := checkedActual
  unfold realCheck at checked
  split at checked
  next f pending =>
    split at checked
    · contradiction
    · rename_i clauses normal
      exact NoRigid.recovers_checked _ f pending clauses (by exact normal)
        (Bool.and_eq_true_iff.mp checked).2 out typed
  next => contradiction

/-- The returned scheme particularly represents the exact least computation. -/
theorem scoped_exact_least :
    ∃ a ∈ (ScopedTrial.resume MixedShape.input).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) MixedShape.least :=
  scoped_mixed_all _ MixedShape.least_declared

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem frozen_empty : (Yulang.I143.C678.resume MixedShape.input).alternatives.isEmpty = true := by
  cbv

/-- The first fixed executable candidate is refuted inside the kernel. -/
theorem frozen_candidate_refuted : ¬ ResolvedRecursiveCoreCompletenessI143C678 := by
  intro complete
  have adm : MixedShape.input.Admissible := by
    unfold Input.Admissible MixedShape.input
    decide +kernel
  obtain ⟨a, found, _⟩ := complete 1 MixedShape.input adm MixedShape.least MixedShape.least_declared
  have empty := frozen_empty
  cases h : (Yulang.I143.C678.resume MixedShape.input).alternatives with
  | nil => simp [h] at found
  | cons a rest => simp [h] at empty

end Yulang.I143.C678.KernelReplay

#print axioms Yulang.I143.C678.KernelReplay.checkedActual
#print axioms Yulang.I143.C678.KernelReplay.scoped_mixed_all
#print axioms Yulang.I143.C678.KernelReplay.scoped_exact_least
#print axioms Yulang.I143.C678.KernelReplay.frozen_empty
#print axioms Yulang.I143.C678.KernelReplay.frozen_candidate_refuted
