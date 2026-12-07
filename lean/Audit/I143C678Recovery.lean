import Yulang.I143NoRigidRecovery678

namespace Yulang.I143.C678.NoRigid.Audit

open Yulang.I142.C677 (infer)
open CommonEffectClauseNormalisation (normalise)

private def realCheck : Bool :=
  match infer MixedShape.input with
  | .deferred f =>
    match normalise (ScopedTrial.prepare f) with
    | none => false
    | some clauses => clauses.length == 1 && clauses.all clauseCheck
  | _ => false

#guard realCheck

/-- The ordinary child grammar disallows these synthesized proper lattice
children; this shape cannot be fed into the previous completeness theorem
on the strength of the exact residual rewrite alone. -/
example : PresenceGeneratedChildGrammar.lower
    (.pair .top (.arrow .bottom .empty (.var ()) .empty) :
      Core.PresenceGeneration.TyTerm Unit) = false := rfl

theorem mixed_exact_readback_of_check (checked : realCheck = true) :
    ∃ a ∈ (ScopedTrial.resume MixedShape.input).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) MixedShape.least := by
  unfold realCheck at checked
  split at checked
  next f pending =>
    split at checked
    · contradiction
    · rename_i clauses normal
      have flags := Bool.and_eq_true_iff.mp checked
      exact mixed_recovers_checked f pending clauses normal flags.2
  next => contradiction

end Yulang.I143.C678.NoRigid.Audit

#print axioms Yulang.I143.C678.NoRigid.run_no_rigid_exact
#print axioms Yulang.I143.C678.NoRigid.model_is_instance
#print axioms Yulang.I143.C678.NoRigid.solveClause_recovers
#print axioms Yulang.I143.C678.NoRigid.recovers_checked
#print axioms Yulang.I143.C678.NoRigid.mixed_recovers_checked
#print axioms Yulang.I143.C678.NoRigid.Audit.mixed_exact_readback_of_check
