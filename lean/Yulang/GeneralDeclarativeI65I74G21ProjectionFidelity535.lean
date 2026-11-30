import Yulang.GeneralDeclarativeI65I74G21TwoRigidChildren535

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (Model Fits visible)
open GeneralDeclarationPatterns (Pattern)
open GeneralNominalCenteredHeadMatExpressions (Expr)

/-- Source receipt identity need not mean the same pair of origin-list
ordinals. Given the same original candidate and argument in one fitted
state, alternate genuine receipts cannot change the output projection. -/
theorem same_original_projected_head_is_stable_under_alternate_fitted_origin_receipts
    {s q w z xs ys first last}
    (candidate : w.candidateOrdinal = z.candidateOrdinal)
    (argument : w.argumentOrdinal = z.argumentOrdinal)
    (h : projectOriginalMixedHead s q w xs = some first)
    (k : projectOriginalMixedHead s q z ys = some last)
    (m : Model) (fit : Fits s m) : xs = ys ∧ first = last := by
  obtain ⟨a⟩ := positive_projection_has_exact_original_assembly h
  obtain ⟨b⟩ := positive_projection_has_exact_original_assembly k
  have seen := a.input.candidateAt
  rw [candidate] at seen
  have decl := Option.some.inj (seen.symm.trans b.input.candidateAt)
  have headAt := a.input.headAt
  rw [decl,argument] at headAt
  have head := Option.some.inj (headAt.symm.trans b.input.headAt)
  obtain ⟨key,args⟩ := Pattern.app.inj (a.written.symm.trans (head.trans b.written))
  obtain ⟨l,r⟩ := repeated_original_read_agrees_on_both_physical_terms_in_any_fitting_model
    a.input b.input argument m fit
  have cb := b.kindCheck
  rw [← key,← args,← l,← r] at cb
  have sameTape := same_known_constructor_and_native_inputs_have_a_unique_kind_tape a.kindCheck cb
  have byOperand : (projectMixedOperand s a.input.left a.input.right a.key a.args) =
      (projectMixedOperand s b.input.left b.input.right b.key b.args) := by
    funext site
    simp only [projectMixedOperand,key,args,l,r]
  have firstStep := congrArg (fun (t : List Site) =>
    t.mapM (projectMixedOperand s a.input.left a.input.right a.key a.args)) sameTape
  have secondStep := congrArg (fun (f : Site → Option Expr) => ys.mapM f) byOperand
  have sameRun := firstStep.trans secondStep
  have sameExprs := Option.some.inj (a.run.symm.trans (sameRun.trans b.run))
  have shape := (congrArg (fun key => Expr.nominal key a.emitted) key).trans
    (congrArg (Expr.nominal b.key) sameExprs)
  exact ⟨sameTape,a.result.trans (shape.trans b.result.symm)⟩

end Yulang.G21OriginalKind535
