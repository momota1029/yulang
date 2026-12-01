import Init
import Init.Omega

namespace Yulang.G21OriginalKind535.CaptureEvidence548

def packSlots {A : Type} : List (List A × List A) → List (List A)
  | [] => []
  | (a,b)::rest => a :: b :: packSlots rest

theorem each_certified_capture_occupies_exactly_two_row_slots {A : Type}
    (caps : List (List A × List A)) : (packSlots caps).length = 2 * caps.length := by
  induction caps with
  | nil => rfl
  | cons p rest ih =>
    cases p
    simp only [packSlots,List.length_cons,ih]
    omega

theorem reading_a_tail_of_two_slots_does_not_rename_any_earlier_index {A : Type}
    (a b : List A) (tail : List (List A)) (n : Nat) :
      (a :: b :: tail)[2 + n]? = tail[n]? := by
  have same : 2 + n = n + 2 := Nat.add_comm _ _
  rw [same]
  rfl

theorem appending_captures_does_not_change_any_already_allocated_row {A : Type}
    (left right : List (List A × List A)) (i : Nat) (inside : i < 2 * left.length) :
    (packSlots (left ++ right))[i]? = (packSlots left)[i]? := by
  induction left generalizing i with
  | nil => simp at inside
  | cons p rest ih =>
    cases p
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        have ok : i < 2 * rest.length := by simp only [List.length_cons] at inside; omega
        exact ih i ok

theorem a_written_capture_pair_reaches_both_its_allocated_slots {A : Type}
    (slots : List (List A × List A)) (i : Nat) (a b : List A)
    (present : slots[i]? = some (a,b)) :
    (packSlots slots)[2*i]? = some a ∧ (packSlots slots)[2*i+1]? = some b := by
  induction slots generalizing i with
  | nil => cases i <;> cases present
  | cons p rest ih =>
    cases p with
    | mk x y =>
      cases i with
      | zero =>
        change some (x,y) = some (a,b) at present
        cases Option.some.inj present
        exact ⟨rfl,rfl⟩
      | succ i =>
        have old := ih i present
        have first : 2*(i+1) = 2 + 2*i := by omega
        have second : 2*(i+1)+1 = 2 + (2*i+1) := by omega
        exact ⟨by simpa only [first,packSlots,reading_a_tail_of_two_slots_does_not_rename_any_earlier_index] using old.1,
               by simpa only [second,packSlots,reading_a_tail_of_two_slots_does_not_rename_any_earlier_index] using old.2⟩

end Yulang.G21OriginalKind535.CaptureEvidence548
