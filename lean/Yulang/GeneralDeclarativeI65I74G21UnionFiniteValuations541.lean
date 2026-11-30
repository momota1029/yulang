import Yulang.GeneralDeclarativeI65I74G21UnionRowBooleanProjection541

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (RowTerm)

def writtenRowFlagRoster541 : RowTerm Nat → List Nat
  | .empty => []
  | .var n => [n]
  | .join a b => writtenRowFlagRoster541 a ++ writtenRowFlagRoster541 b

theorem written_row_name_roster_has_exactly_all_syntax_names541 (r : RowTerm Nat) (n : Nat) :
    n ∈ writtenRowFlagRoster541 r ↔ authoredRowWrittenName541 r n := by
  induction r <;> simp_all [writtenRowFlagRoster541,authoredRowWrittenName541]

def overwriteUnionFlag541 (bits : UnionRowFlags541) (name : Nat) (value : Bool) : UnionRowFlags541 :=
  fun k => if k = name then value else bits k

def enumerateUnionFlags541 : List Nat → List UnionRowFlags541
  | [] => [fun _ => false]
  | n :: ns => (enumerateUnionFlags541 ns).flatMap fun bits =>
    [overwriteUnionFlag541 bits n false,overwriteUnionFlag541 bits n true]

theorem every_flag_assignment_has_an_enumerated_copy_on_the_given_roster541
    (names : List Nat) (bits : UnionRowFlags541) :
    ∃ tested ∈ enumerateUnionFlags541 names, ∀ n ∈ names, tested n = bits n := by
  induction names with
  | nil => exact ⟨fun _ => false,List.Mem.head _,fun k h => False.elim (List.not_mem_nil h)⟩
  | cons n ns ih =>
    obtain ⟨prior,there,exactPrior⟩ := ih
    let current := overwriteUnionFlag541 prior n (bits n)
    have choice : current ∈ [overwriteUnionFlag541 prior n false,overwriteUnionFlag541 prior n true] := by
      cases value : bits n <;> simp [current,value]
    refine ⟨current,List.mem_flatMap.mpr ⟨prior,there,choice⟩,?_⟩
    intro k present
    by_cases isNew : k = n
    · subst k
      simp [current,overwriteUnionFlag541]
    · have before := (List.mem_cons.mp present).resolve_left isNew
      simpa only [current,overwriteUnionFlag541,ite_eq_right isNew] using exactPrior k before

theorem flags_agreeing_on_a_written_row_roster_compute_its_same_truth_value541
    (r : RowTerm Nat) {a b : UnionRowFlags541}
    (agree : ∀ n ∈ writtenRowFlagRoster541 r, a n = b n) :
    evalWrittenRowFlags541 a r = evalWrittenRowFlags541 b r := by
  induction r with
  | empty => rfl
  | var n =>
    exact agree n (List.Mem.head _)
  | join x y hx hy =>
    change (evalWrittenRowFlags541 a x || evalWrittenRowFlags541 a y) =
      (evalWrittenRowFlags541 b x || evalWrittenRowFlags541 b y)
    rw [hx (fun n mem => agree n (List.mem_append_left _ mem)),
      hy (fun n mem => agree n (List.mem_append_right _ mem))]

end Yulang.G21OriginalKind535
