import Yulang.GeneralDeclarativeI65I74OriginalOriginPoint497
import Yulang.GeneralDeclarativeI65I74OriginalScalarInspection496

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeI65 (Origin)
open RetainedFull445 (FullProblem)

structure OriginalWhereCenter497 where
  root : Capture
  point : OpenOriginPoint497

def OriginalWhereCenter497.names (v : OriginalWhereCenter497) : RawTailNames493 :=
  ⟨v.root.center,v.point.label,v.point.field,v.point.tail⟩

def OriginalWhereCenter497.row (v : OriginalWhereCenter497) : GeneralDeclarativeHead320.Equation :=
  openRow v.root.center v.point.label v.point.field v.point.tail

def IsOriginalWhereCenter497 (p : FullProblem) (v : OriginalWhereCenter497) : Prop :=
  p.old.root.demand.arguments = [v.root] ∧
  OriginalOriginPoint497 p.old.state.core.origins v.root.center v.point ∧
  v.row ∈ p.old.state.core.current.ordinary.equations

def originalWhereCenters497 (p : FullProblem) : List OriginalWhereCenter497 :=
  match p.old.root.demand.arguments with
  | [root] => ((originalOriginPoints497 p.old.state.core.origins root.center).map
      (fun point => (⟨root,point⟩ : OriginalWhereCenter497))).filter fun v =>
        decide (v.row ∈ p.old.state.core.current.ordinary.equations)
  | _ => []

theorem original_where_center_reader_is_exact497 (p : FullProblem) (v : OriginalWhereCenter497) :
    v ∈ originalWhereCenters497 p ↔ IsOriginalWhereCenter497 p v := by
  constructor
  · intro seen
    unfold originalWhereCenters497 at seen
    split at seen
    · rename_i root args
      obtain ⟨mem,written⟩ := List.mem_filter.mp seen
      obtain ⟨pt,here,rfl⟩ := List.mem_map.mp mem
      exact ⟨args,(original_origin_points_are_exhaustive497 ..).mp here,of_decide_eq_true written⟩
    · cases seen
  · rintro ⟨args,here,written⟩
    rcases v with ⟨root,point⟩
    simp only [originalWhereCenters497,args,List.mem_filter,decide_eq_true_eq]
    exact ⟨List.mem_map.mpr ⟨point,(original_origin_points_are_exhaustive497 ..).mpr here,rfl⟩,written⟩

def OriginalWhereCenter497.ofSpan (a : RawWhereSpan494) : OriginalWhereCenter497 :=
  ⟨a.root,⟨a.origins.center,a.label,a.field.center,a.tail.center⟩⟩

theorem exact_roster_locator_is_just_its_center_and_same_literal_claim497
    (p : FullProblem) (a : RawWhereSpan494) (c : RawTailCandidateClaim493) :
    OriginalFieldLocator496 p a c ↔
      IsOriginalWhereCenter497 p (.ofSpan a) ∧
        OriginalRosterTailCandidate493 p (OriginalWhereCenter497.ofSpan a).names c := by
  unfold OriginalFieldLocator496 IsOriginalWhereCenter497
  constructor
  · rintro ⟨args,src,row,cell⟩
    exact ⟨⟨args,src,row⟩,cell⟩
  · rintro ⟨⟨args,src,row⟩,cell⟩
    exact ⟨args,src,row,cell⟩

/-- Proof adapter for C496's center-only relation. Do not use this
artificial triple as a lower- or upper-mode source receipt. -/
def OriginalWhereCenter497.centerOnlyView (v : OriginalWhereCenter497) : RawWhereSpan494 :=
  ⟨v.root,v.point.label,⟨v.point.field,v.point.field,v.point.field⟩,
    ⟨v.point.tail,v.point.tail,v.point.tail⟩,⟨v.point.index,v.point.index,v.point.index⟩⟩

theorem taking_the_center_of_the_local_proof_adapter_is_identity497 (v : OriginalWhereCenter497) :
    OriginalWhereCenter497.ofSpan v.centerOnlyView = v := by
  cases v
  rfl

theorem an_original_center_and_claim_suffice_for_the_c496_center_only_relation497
    {p : FullProblem} {v : OriginalWhereCenter497} {c : RawTailCandidateClaim493}
    (src : IsOriginalWhereCenter497 p v) (claim : OriginalRosterTailCandidate493 p v.names c) :
    OriginalFieldLocator496 p v.centerOnlyView c := by
  rw [exact_roster_locator_is_just_its_center_and_same_literal_claim497,
    taking_the_center_of_the_local_proof_adapter_is_identity497]
  exact ⟨src,claim⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
