import Yulang.GeneralDeclarativeI65I74G08ComputeOpenReceipt519

set_option maxHeartbeats 20000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open CandidateTape485
open Producer479 (Trail Site)
open ObservationAlternatives473 (graphOf)
open QuotientObservation471 (ReturnsUpToEquality)

theorem the_last_named_open_path_coordinate_is_its_independently_checked_terminal519
    {n s pos rel first moves points finish bit}
    (walk : @Trail n s pos rel first moves points finish bit) :
    (first.index :: points).getLast? = some finish.index := by
  induction walk with
  | stop => rfl
  | @step _ next _ _ _ points _ _ _ _ _ ih =>
    exact (List.getLast?_cons_cons ..).trans ih

def OpenKeyReturns519 {n : Nat} (s : GeneralDeclarativeI65.State)
    (pos : ObservationAlternatives473.Positions n) (k : CandidateVisitKey485 n) : Prop :=
  ∃ j, k.points.getLast? = some j ∧ ReturnsUpToEquality (graphOf s pos) j

theorem the_signed_open_path_bit_is_exactly_return_at_the_end_of_its_ordered_key519
    {n p gd pos rel i w} (path : @OriginalOpenPath519 n p gd pos rel i w) :
    path.sign = true ↔ OpenKeyReturns519 p.old.state.core pos (candidateVisitKey485 w) := by
  have index := the_last_named_open_path_coordinate_is_its_independently_checked_terminal519 path.trail
  change (candidateVisitKey485 w).points.getLast? = some path.finish.index at index
  have meaning := (a_read_open_signed_path_keeps_the_original_cell_and_checks_its_own_terminal_return519 path).2.2
  constructor
  · intro yes
    exact ⟨_,index,meaning.mp yes⟩
  · rintro ⟨found,atEnd,recurs⟩
    have same : found = path.finish.index := Option.some.inj (atEnd.symm.trans index)
    exact meaning.mpr (same ▸ recurs)

theorem any_open_candidate_sign_is_true_iff_an_exact_planned_key_independently_returns519
    {n p gd pos rel i allow keys ws bits}
    (checked : @ExactOpenFootprint519 n p gd pos rel i allow keys ws bits) :
    bits.any id = true ↔ ∃ k ∈ keys, OpenKeyReturns519 p.old.state.core pos k := by
  induction checked with
  | nil => simp
  | @cons w keys rest bits path proper auth tail ih =>
    simp only [List.any_cons,id_eq,Bool.or_eq_true,ih,List.mem_cons]
    rw [the_signed_open_path_bit_is_exactly_return_at_the_end_of_its_ordered_key519 path]
    constructor
    · rintro (first|⟨_,member,recurs⟩)
      · exact ⟨_,.inl rfl,first⟩
      · exact ⟨_,.inr member,recurs⟩
    · rintro ⟨k,first|more,recur⟩
      · subst k
        exact .inl recur
      · exact .inr ⟨k,more,recur⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
