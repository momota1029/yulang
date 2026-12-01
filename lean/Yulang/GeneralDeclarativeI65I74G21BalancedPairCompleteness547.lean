import Yulang.GeneralDeclarativeI65I74G21BalancedHeaderPairs547

namespace Yulang.G21OriginalKind535.SharedPlace546

variable {A Key : Type} [DecidableEq Key]

theorem a_balanced_finite_family_of_halves_can_be_paired_by_the_greedy_gatherer
    (key : A → Key) (left : A → Bool) (order : A → A → Option (A × A))
    (eligible : ∀ a b, (order a b).isSome = true ↔ key b = key a ∧ left b ≠ left a)
    (fuel : Nat) (xs : List A) (capacity : xs.length ≤ fuel)
    (balance : ∀ k, headerBalance key left k xs = 0) :
    ∃ ys, gatherPairs order fuel xs = some ys := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨[],rfl⟩
    | cons _ _ => simp at capacity
  | succ n ih =>
    cases xs with
    | nil => exact ⟨[],rfl⟩
    | cons a tail =>
      obtain ⟨b,mem,same,opp⟩ :=
        a_balanced_head_has_an_opposite_written_half_at_its_own_header key left a tail (balance (key a))
      obtain ⟨⟨found,remaining⟩,picked⟩ :=
        if_any_eligible_written_partner_exists_then_the_first_selection_succeeds
          (fun x => (order a x).isSome) tail ⟨b,mem,(eligible a b).mpr ⟨same,opp⟩⟩
      obtain ⟨foundGood,preserved⟩ := selected_partner_is_a_real_match_and_preserves_multiplicity
        (fun x => (order a x).isSome) tail picked
      obtain ⟨foundSame,foundOpp⟩ := (eligible a found).mp foundGood
      have leftEnough : remaining.length ≤ n := by
        have l := preserved.length_eq
        simp only [List.length_cons] at l capacity
        omega
      have leftBalanced : ∀ k, headerBalance key left k remaining = 0 := by
        intro k
        have h := a_permutation_does_not_change_any_signed_header_balance key left k (preserved.cons a)
        rw [balance k] at h
        change 0 = sideWeight key left k a + (sideWeight key left k found + headerBalance key left k remaining) at h
        rw [← Int.add_assoc,opposite_halves_at_one_header_cancel_at_every_header key left k a found foundSame foundOpp,
          Int.zero_add] at h
        exact h.symm
      obtain ⟨zs,more⟩ := ih remaining leftEnough leftBalanced
      cases h : order a found with
      | none => simp [h] at foundGood
      | some pick =>
        obtain ⟨one,two⟩ := pick
        exact ⟨one::two::zs,by simp [gatherPairs,picked,h,more]⟩

theorem a_successfully_paired_family_has_balanced_headers
    (key : A → Key) (left : A → Bool) (order : A → A → Option (A × A))
    (onlyPairs : ∀ a b a' b', order a b = some (a',b') →
      key b' = key a' ∧ left b' ≠ left a')
    (noLoss : ∀ a b a' b', order a b = some (a',b') → [a,b].Perm [a',b'])
    (fuel : Nat) (xs ys : List A) (done : gatherPairs order fuel xs = some ys) :
    ∀ k, headerBalance key left k xs = 0 := by
  have perm := reordering_eligible_pairs_preserves_original_entry_multiplicity order noLoss fuel xs ys done
  have pairs := successful_gathering_contains_only_the_selected_eligible_adjacent_pairs order
    (fun a b => key b = key a ∧ left b ≠ left a) onlyPairs fuel xs ys done
  intro k
  rw [a_permutation_does_not_change_any_signed_header_balance key left k perm]
  let rec aux (l : List A) : adjacentPairsGood (fun x y => key y = key x ∧ left y ≠ left x) l →
      headerBalance key left k l = 0 := by
    match l with
    | [] => intro _; rfl
    | [_] => intro bad; cases bad
    | x::y::rs =>
      intro h
      change sideWeight key left k x + (sideWeight key left k y + headerBalance key left k rs) = 0
      rw [← Int.add_assoc,opposite_halves_at_one_header_cancel_at_every_header key left k x y h.1.1 h.1.2,
        Int.zero_add]
      exact aux rs h.2
  exact aux ys pairs

end Yulang.G21OriginalKind535.SharedPlace546
