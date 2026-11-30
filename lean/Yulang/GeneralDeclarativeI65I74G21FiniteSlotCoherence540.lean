import Yulang.FiniteWorklist

namespace Yulang.G21OriginalKind535
universe u v
variable {A : Type u} {B : Type v}

def FiniteSlotCoherence540 (slot : A → Nat) (value : A → B) (rows : List A) : Prop :=
  ∀ a ∈ rows, ∀ b ∈ rows, slot a = slot b → value a = value b

def finiteFirstSlotValues540 (slot : A → Nat) (value : A → B) (rows : List A) :
    Nat → Option B :=
  fun n => (rows.find? fun a => decide (slot a = n)).map value

theorem actual_slot_values_make_all_same_slot_members_agree540
    {slot : A → Nat} {value : A → B} {rows : List A} {stored : Nat → Option B}
    (valid : ∀ a ∈ rows, stored (slot a) = some (value a)) :
    FiniteSlotCoherence540 slot value rows := by
  intro a h b k same
  have aOk := valid a h
  have bOk := valid b k
  rw [same] at aOk
  exact Option.some.inj (aOk.symm.trans bOk)

theorem finite_first_slot_reader_recovers_every_requirement_exactly540
    {slot : A → Nat} {value : A → B} {rows : List A}
    (good : FiniteSlotCoherence540 slot value rows) (a : A) (member : a ∈ rows) :
    finiteFirstSlotValues540 slot value rows (slot a) = some (value a) := by
  unfold finiteFirstSlotValues540
  cases found : rows.find? (fun b => decide (slot b = slot a)) with
  | none => exact False.elim ((List.find?_eq_none.mp found) a member (by simp))
  | some b =>
    change some (value b) = some (value a)
    have h := List.mem_of_find?_eq_some found
    have hEq : decide (slot b = slot a) = true :=
      List.find?_some (p := fun c : A => decide (slot c = slot a)) found
    have eq : slot b = slot a := of_decide_eq_true hEq
    rw [good b h a member eq]

theorem a_shared_slot_table_is_realizable_exactly_when_its_finite_rows_agree540
    (slot : A → Nat) (value : A → B) (rows : List A) :
    (∃ stored : Nat → Option B, ∀ a ∈ rows, stored (slot a) = some (value a)) ↔
      FiniteSlotCoherence540 slot value rows := by
  constructor
  · rintro ⟨_, found⟩
    exact actual_slot_values_make_all_same_slot_members_agree540 found
  · intro h
    exact ⟨finiteFirstSlotValues540 slot value rows,finite_first_slot_reader_recovers_every_requirement_exactly540 h⟩

theorem first_slot_reader_does_not_invent_a_value_for_an_unmentioned_slot540
    (slot : A → Nat) (value : A → B) (rows : List A) {n : Nat}
    (missing : ∀ a ∈ rows, slot a ≠ n) :
    finiteFirstSlotValues540 slot value rows n = none := by
  have none : rows.find? (fun a => decide (slot a = n)) = none :=
    List.find?_eq_none.mpr (fun a member evidence => missing a member (of_decide_eq_true evidence))
  simp only [finiteFirstSlotValues540,none,Option.map_none]

end Yulang.G21OriginalKind535
