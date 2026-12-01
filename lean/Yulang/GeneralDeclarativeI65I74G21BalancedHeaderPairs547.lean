import Yulang.GeneralDeclarativeI65I74G21PartnerPermutation547
import Init.Omega

namespace Yulang.G21OriginalKind535.SharedPlace546

variable {α Key : Type} [DecidableEq Key]

def sideWeight (key : α → Key) (left : α → Bool) (k : Key) (a : α) : Int :=
  if key a = k then (if left a then 1 else -1) else 0

def headerBalance (key : α → Key) (left : α → Bool) (k : Key) (xs : List α) : Int :=
  xs.foldr (fun a z => sideWeight key left k a + z) 0

theorem a_permutation_does_not_change_any_signed_header_balance
    (key : α → Key) (left : α → Bool) (k : Key)
    {xs ys : List α} (same : xs.Perm ys) :
    headerBalance key left k xs = headerBalance key left k ys := by
  induction same with
  | nil => rfl
  | cons x _ ih => change _ + headerBalance key left k _ = _ + headerBalance key left k _; rw [ih]
  | swap a b tail => simp only [headerBalance,List.foldr_cons,Int.add_left_comm]
  | trans _ _ h q => exact h.trans q

theorem balance_without_opposite_halves_has_the_sign_of_its_existing_halves
    (key : α → Key) (left : α → Bool) (k : Key) (side : Bool) (xs : List α)
    (all : ∀ a ∈ xs, key a = k → left a = side) :
    (side = true → 0 ≤ headerBalance key left k xs) ∧
      (side = false → headerBalance key left k xs ≤ 0) := by
  induction xs with
  | nil => simp [headerBalance]
  | cons a t ih =>
    have tail := ih (fun x hx => all x (List.Mem.tail _ hx))
    constructor <;> intro parity
    · have tailOk := tail.1 parity
      change 0 ≤ sideWeight key left k a + headerBalance key left k t
      by_cases hk : key a = k
      · have aleft := all a (List.Mem.head _) hk
        simp [sideWeight,hk,aleft,parity]
        omega
      · simpa [sideWeight,hk] using tailOk
    · have tailOk := tail.2 parity
      change sideWeight key left k a + headerBalance key left k t ≤ 0
      by_cases hk : key a = k
      · have aleft := all a (List.Mem.head _) hk
        simp [sideWeight,hk,aleft,parity]
        omega
      · simpa [sideWeight,hk] using tailOk

theorem a_balanced_head_has_an_opposite_written_half_at_its_own_header
    (key : α → Key) (left : α → Bool) (a : α) (xs : List α)
    (balanced : headerBalance key left (key a) (a::xs) = 0) :
    ∃ b ∈ xs, key b = key a ∧ left b ≠ left a := by
  apply Classical.byContradiction
  intro bad
  have all (b : α) (mem : b ∈ xs) (same : key b = key a) : left b = left a :=
    Classical.byContradiction (fun opposite => bad ⟨b,mem,same,opposite⟩)
  have sign := balance_without_opposite_halves_has_the_sign_of_its_existing_halves key left (key a) (left a) xs all
  change sideWeight key left (key a) a + headerBalance key left (key a) xs = 0 at balanced
  cases side : left a
  · have n := sign.2 side
    simp [sideWeight,side] at balanced
    omega
  · have n := sign.1 side
    simp [sideWeight,side] at balanced
    omega

theorem opposite_halves_at_one_header_cancel_at_every_header
    (key : α → Key) (left : α → Bool) (k : Key) (a b : α)
    (same : key b = key a) (opp : left b ≠ left a) :
    sideWeight key left k a + sideWeight key left k b = 0 := by
  by_cases hk : key a = k
  · cases h : left a <;> cases h' : left b <;> simp_all [sideWeight]
  · simp [sideWeight,same,hk]

end Yulang.G21OriginalKind535.SharedPlace546
