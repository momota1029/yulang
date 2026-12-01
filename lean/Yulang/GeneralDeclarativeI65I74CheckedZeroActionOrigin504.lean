import Yulang.GeneralDeclarativeI65I74SourceSupplyPairedWorklist503

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeWitnessLiteral349 (eqExpr eq_expr)

def checkZeroActionOrigin504 (rows : List Equation) (fromSite toSite : Nat) : Bool :=
  (pairedOriginSearch503 rows (.variable 0,.variable fromSite)).any fun p =>
    eqExpr p.1 (.variable 0) && eqExpr p.2 (.variable toSite)

theorem exact_directed_zero_action_origin504 (rows : List Equation) (a b : Nat) :
    checkZeroActionOrigin504 rows a b = true ↔
      OriginProbe502 rows (.variable a) [] (.variable b) := by
  rw [checkZeroActionOrigin504,List.any_eq_true]
  constructor
  · rintro ⟨⟨left,right⟩,there,yes⟩
    have b1 := Bool.and_eq_true_iff.mp yes
    have hl := (eq_expr ..).mp b1.1
    have hr := (eq_expr ..).mp b1.2
    change left = .variable 0 at hl
    change right = .variable b at hr
    subst left
    subst right
    obtain ⟨path,written,physical⟩ :=
      (exact_finite_worklist_search_for_all_shared_original_probe_paths503 ..).mp there
    cases written with
    | here => exact physical
    | chase outside _ => cases outside
  · intro given
    refine ⟨(.variable 0,.variable b),?_,?_⟩
    · exact (exact_finite_worklist_search_for_all_shared_original_probe_paths503 ..).mpr ⟨[],.here,given⟩
    · exact Bool.and_eq_true_iff.mpr ⟨(eq_expr ..).mpr rfl,(eq_expr ..).mpr rfl⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
