import Yulang.GeneralDeclarativeI65I74G07PacketSharedPredecessors515

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open SplitEscape446 (mask bitValue mask_lt_two_power446)

theorem erase_dups_commutes_with_filter_for_any_name_predicate515 (f : Nat → Bool) (xs : List Nat) :
    (xs.filter f).eraseDups = xs.eraseDups.filter f := by
  match xs with
  | [] => rfl
  | x :: tail =>
    have sub : (tail.filter fun b => !(b == x)).length < (x :: tail).length :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    rw [List.eraseDups_cons]
    by_cases h : f x = true
    · simp only [List.filter_cons, h, ↓reduceIte, List.eraseDups_cons, List.cons.injEq, true_and]
      rw [← erase_dups_commutes_with_filter_for_any_name_predicate515 f
        (tail.filter fun b => !(b == x))]
      congr 1
      simp only [List.filter_filter]
      congr 1
      funext b
      exact Bool.and_comm _ _
    · have hf : f x = false := Bool.eq_false_iff.mpr h
      simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte]
      rw [← erase_dups_commutes_with_filter_for_any_name_predicate515 f
        (tail.filter fun b => !(b == x))]
      congr 1
      have eq : ∀ b, (!(b == x) && f b) = f b := by
        intro b
        by_cases same : b = x
        · subst b; simp [hf]
        · simp [beq_eq_false_iff_ne.mpr same]
      simp only [List.filter_filter]
      apply congrArg (fun g => tail.filter g)
      funext b
      rw [Bool.and_comm,eq]
termination_by xs.length

theorem mask_append_binary_words515 (left right : List Nat) (bit : Nat → Bool) :
    mask (left ++ right) bit = mask left bit + 2 ^ left.length * mask right bit := by
  induction left with
  | nil => simp [mask]
  | cons a as ih =>
    simp only [List.cons_append,mask,List.length_cons,ih,Nat.pow_succ,
      Nat.mul_add,Nat.mul_comm (2 ^ as.length) 2,Nat.mul_assoc]
    omega

/-- Delete the indicated bit then prepend the real site bit at the low end. -/
def moveRankWordToFront515 (baseWord : Nat) (position : Option Nat) (siteBit : Bool) : Nat :=
  match position with
  | none => 2 * baseWord + bitValue siteBit
  | some i =>
    let low := 2 ^ i
    2 * (baseWord % low + low * (baseWord / (low * 2))) + bitValue siteBit

theorem dividing_out_the_old_site_preserves_every_other_bit515
    (left right : List Nat) (site : Nat) (bit : Nat → Bool) :
    moveRankWordToFront515 (mask (left ++ site :: right) bit) (some left.length) (bit site) =
      mask (site :: (left ++ right)) bit := by
  have coeff : 0 < 2 ^ left.length := Nat.two_pow_pos _
  have low := mask_lt_two_power446 left bit
  have smallBit : bitValue (bit site) ≤ 1 := by cases bit site <;> decide
  let p := 2 ^ left.length
  have full : mask (left ++ site :: right) bit =
      (mask left bit + p * bitValue (bit site)) + (p*2) * mask right bit := by
    rw [mask_append_binary_words515,mask]
    change mask left bit + p * (2 * mask right bit + bitValue (bit site)) = _
    rw [Nat.mul_add,← Nat.mul_assoc]
    omega
  have rem : mask (left ++ site :: right) bit % p = mask left bit := by
    rw [full]
    rw [Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low]
  have div : mask (left ++ site :: right) bit / (p * 2) = mask right bit := by
    rw [full,Nat.add_mul_div_left _ _ (Nat.mul_pos coeff (by decide)),Nat.div_eq_of_lt]
    · simp
    · have hb := Nat.mul_le_mul_left p smallBit
      rw [Nat.mul_one] at hb
      change mask left bit < p at low
      rw [Nat.mul_succ]; simp only [Nat.mul_one]
      omega
  simp only [moveRankWordToFront515]
  change 2 * (mask (left ++ site :: right) bit % p + p * (mask (left ++ site :: right) bit / (p*2))) +
    bitValue (bit site) = _
  rw [rem,div,mask,mask_append_binary_words515]

theorem erase_dups_rank_order_has_no_repeated_position515 (xs : List Nat) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | x :: tail =>
    have sub : (tail.filter fun b => !(b == x)).length < (x :: tail).length :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    rw [List.eraseDups_cons,List.nodup_cons]
    constructor
    · simp
    · exact erase_dups_rank_order_has_no_repeated_position515 _
termination_by xs.length

def positionInRankOrder515 (base : List Nat) (site : Nat) : Option Nat :=
  let i := base.idxOf site
  if i < base.length then some i else none

theorem moving_a_site_to_the_front_is_exact_in_the_first_name_order515
    (source : List Nat) (site : Nat) (bit : Nat → Bool) :
    let base := source.eraseDups
    moveRankWordToFront515 (mask base bit) (positionInRankOrder515 base site) (bit site) =
      mask ((site :: source).eraseDups) bit := by
  let base := source.eraseDups
  change moveRankWordToFront515 (mask base bit) (positionInRankOrder515 base site) (bit site) = _
  rw [List.eraseDups_cons,erase_dups_commutes_with_filter_for_any_name_predicate515]
  change _ = mask (site :: base.filter (fun b => !(b == site))) bit
  unfold positionInRankOrder515
  by_cases h : base.idxOf site < base.length
  · simp only [h, ↓reduceIte]
    let l := base.take (base.idxOf site)
    let r := base.drop (base.idxOf site + 1)
    have elem : base[base.idxOf site] = site := List.getElem_idxOf h
    have split : base = l ++ site :: r := by
      rw [← List.take_append_drop (base.idxOf site) base, List.drop_eq_getElem_cons h,elem]
    have len : l.length = base.idxOf site := by
      simp [l,Nat.min_eq_left (Nat.le_of_lt h)]
    have nodup : base.Nodup := erase_dups_rank_order_has_no_repeated_position515 source
    rw [split] at nodup
    have absent : site ∉ l ∧ site ∉ r := by
      grind [List.nodup_append]
    have eqfilter : base.filter (fun b => !(b == site)) = l ++ r := by
      rw [split,List.filter_append]
      have preserve (xs : List Nat) (no : site ∉ xs) :
          xs.filter (fun b => !(b == site)) = xs := by
        apply List.filter_eq_self.mpr
        intro b hit
        have ne : b ≠ site := fun coincident => no (coincident ▸ hit)
        simp [beq_eq_false_iff_ne.mpr ne]
      simp [preserve l absent.1,preserve r absent.2]
    rw [eqfilter,← len]
    rw [show mask base bit = mask (l ++ site :: r) bit from congrArg (fun s => mask s bit) split]
    exact dividing_out_the_old_site_preserves_every_other_bit515 l r site bit
  · simp only [h, ↓reduceIte]
    have absent : site ∉ base := fun hit => h (List.idxOf_lt_length_iff.mpr hit)
    have unchanged : base.filter (fun b => !(b == site)) = base := by
      apply List.filter_eq_self.mpr
      intro b hit
      have ne : b ≠ site := fun coincident => absent (coincident ▸ hit)
      simp [beq_eq_false_iff_ne.mpr ne]
    rw [unchanged]
    rfl

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
