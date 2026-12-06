import Std

namespace Dots.I137.C665.RecoveryOrdinal

/-- Rust's max representable stored ordinal. push must reserve the next
counter before returning the current ordinal to its callback. -/
def u32Max : Nat := 4294967295

/-- A local ordinal-only model, holding every other checked invariant fixed. -/
def reserve (cap ordinal : Nat) : Option Nat :=
  if ordinal < cap then some (ordinal+1) else none

def reserveMany (cap : Nat) : Nat → Nat → Option Nat
  | start, 0 => some start
  | start, n+1 => (reserve cap start).bind (fun next => reserveMany cap next n)

theorem exact_reservation (cap start count : Nat) (valid : start ≤ cap) :
    reserveMany cap start count =
      if start+count ≤ cap then some (start+count) else none := by
  induction count generalizing start with
  | zero => simp [reserveMany, valid]
  | succ count ih =>
    by_cases h : start < cap
    · have v : start+1 ≤ cap := by omega
      have e : start+1+count = start+(count+1) := by omega
      simp [reserveMany,reserve,h,ih _ v,e]
    · have bad : ¬ start+(count+1) ≤ cap := by omega
      simp [reserveMany,reserve,h,bad]

theorem valid_emission_count (cap start count : Nat) (valid : start ≤ cap) :
    (reserveMany cap start count).isSome = true ↔ start + count ≤ cap := by
  rw [exact_reservation _ _ _ valid]
  by_cases h : start+count ≤ cap <;> simp [h]

theorem grouping_preserves_capacity_in_one_direction (cap start pre suffix fragments : Nat)
    (valid : start ≤ cap) (nonempty : 0 < fragments)
    (fits : (reserveMany cap start (pre+fragments+suffix)).isSome = true) :
    (reserveMany cap start (pre+1+suffix)).isSome = true := by
  apply (valid_emission_count _ _ _ valid).mpr
  have p := (valid_emission_count _ _ _ valid).mp fits
  omega

theorem grouping_changes_next_ordinal (cap start pre suffix fragments : Nat)
    (valid : start ≤ cap) (many : 1 < fragments)
    (fits : start+(pre+fragments+suffix) ≤ cap) :
    reserveMany cap start (pre+1+suffix) ≠
      reserveMany cap start (pre+fragments+suffix) := by
  have f : start+(pre+1+suffix) ≤ cap := by omega
  rw [exact_reservation _ _ _ valid, exact_reservation _ _ _ valid]
  simp [f, fits]
  omega

theorem real_cap_synthetic_contrast :
    reserveMany u32Max (u32Max - 1) 1 = some u32Max ∧
    reserveMany u32Max (u32Max - 1) 2 = none ∧
    reserve u32Max u32Max = none := by decide

/-- A lone unrelated raw error can't be classified from a failed projection
as if the successful public result were an empty recovery array. -/
theorem error_is_not_empty_success (cap start count : Nat) (valid : start ≤ cap)
    (overflow : cap < start+count) :
    reserveMany cap start count = none := by
  rw [exact_reservation _ _ _ valid]
  simp [Nat.not_le.mpr overflow]

#print axioms exact_reservation
#print axioms valid_emission_count
#print axioms grouping_preserves_capacity_in_one_direction
#print axioms grouping_changes_next_ordinal
#print axioms real_cap_synthetic_contrast
#print axioms error_is_not_empty_success
end Dots.I137.C665.RecoveryOrdinal
