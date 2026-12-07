import Yulang.I143DirectRecovery678

namespace Yulang.I143.C678.OneCoverage

open Yulang.I142.C677 (Input Declarative raw infer)
open Yulang.I141.C675 (eraseZeroUniversals)
open CommonEffectRequestGeneration (Computation Declaration)
open Core.PresenceGeneration (Comp)

private def flip : Declaration Empty := ⟨0,19,[],.base .unit,.base .bool⟩
private def one : Input 1 := ⟨[flip], [], .lam (.lit .int)⟩
private def pureType : Computation :=
  Comp.pure Common.model (Comp.arrow Common.model (Comp.pure Common.model (.base .unit))
    (Comp.pure Common.model (.base .int)))
private def delayed : Computation := (pureType.1, (CommonSignedRows.commonAlgebra 1).head 19)

private theorem pure_declared : Declarative one pureType := by
  exact .lam (.lit ⟨Common.subtype_refl _,Common.rowLe_refl _⟩)
    ⟨Common.subtype_refl _,Common.rowLe_refl _⟩

private def check : Bool :=
  match CommonEffectClauseNormalisation.normalise (eraseZeroUniversals (raw one)) with
  | none => false
  | some cs => cs.all DirectRecovery.clauseCheck

#guard check

private theorem checked : check = true := by cbv

/-- The *same* actual readback with empty immediate row witnesses the
wider result by subsumption. No extra returned alternative is needed. -/
theorem readback_pure_and_weakens :
    ∃ a ∈ (infer one).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) pureType ∧
      Comp.le Common.model (a.instantiate rows values) delayed := by
  have wk : one.declarations.wellKinded = true := by decide +kernel
  have distinct : (one.declarations.map Declaration.key).Nodup := by decide +kernel
  have actual := checked
  unfold check at actual
  split at actual
  · contradiction
  · rename_i cs computed
    obtain ⟨a,member,rows,values,eq⟩ := DirectRecovery.infer_direct_recovers one wk distinct cs
      computed actual pureType pure_declared
    refine ⟨a,member,rows,values,eq,eq.1.1,?_⟩
    exact Common.rowLe_trans eq.2.1 (Common.rowEmpty_le _)

end Yulang.I143.C678.OneCoverage

#print axioms Yulang.I143.C678.OneCoverage.readback_pure_and_weakens
