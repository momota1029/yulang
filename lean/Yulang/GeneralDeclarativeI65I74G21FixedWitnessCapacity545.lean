import Yulang.GeneralDeclarativeI65I74G21FiniteSupportEffectProfiles545

namespace Yulang.G21OriginalKind535.FixedEffect545
open Common (Occurrence)

def freshPoint (table : List (List Occurrence)) (k : Nat) : Occurrence :=
  (beyond table.flatten + k,[])

def finiteWitnessPool (table : List (List Occurrence)) (cap : Nat) : List Occurrence :=
  table.flatten ++ (List.range cap).map (freshPoint table)

theorem a_fresh_representative_never_collides_with_an_actual_supported_occurrence
    (table : List (List Occurrence)) (i : Nat) : freshPoint table i ∉ table.flatten := by
  intro h
  have small := beyond_is_strictly_bigger_than_each_listed_head _ _ h
  simp only [freshPoint] at small
  omega

def outerWitnesses (table : List (List Occurrence)) (chosen : List Occurrence) :=
  chosen.filter (fun o => decide (o ∉ table.flatten))

def remapWitness (table : List (List Occurrence)) (chosen : List Occurrence) (o : Occurrence) : Occurrence :=
  if o ∈ table.flatten then o else freshPoint table ((outerWitnesses table chosen).idxOf o)

theorem every_selected_occurrence_moves_into_the_bounded_pool_with_its_actual_profile
    (table : List (List Occurrence)) (chosen : List Occurrence) (cap : Nat) (limit : chosen.length ≤ cap)
    (o : Occurrence) (inChosen : o ∈ chosen) :
    remapWitness table chosen o ∈ finiteWitnessPool table cap ∧
      supportBits table (remapWitness table chosen o) = supportBits table o := by
  unfold remapWitness finiteWitnessPool
  by_cases inSupport : o ∈ table.flatten
  · simp [inSupport]
  · rw [ite_eq_right inSupport]
    have outer : o ∈ outerWitnesses table chosen := List.mem_filter.mpr ⟨inChosen,decide_eq_true inSupport⟩
    have len := Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr outer) (Nat.le_trans (List.length_filter_le ..) limit)
    refine ⟨List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr len)),?_⟩
    rw [outside_support_matches_the_empty_profile table _ (a_fresh_representative_never_collides_with_an_actual_supported_occurrence table _),
      outside_support_matches_the_empty_profile table o inSupport]

theorem remapping_preserves_distinct_witnesses_even_when_their_outside_profiles_agree
    (table : List (List Occurrence)) (chosen : List Occurrence) {x y : Occurrence}
    (hx : x ∈ chosen) (hy : y ∈ chosen)
    (same : remapWitness table chosen x = remapWitness table chosen y) : x = y := by
  unfold remapWitness at same
  by_cases ix : x ∈ table.flatten <;> by_cases iy : y ∈ table.flatten
  · simpa [ix,iy] using same
  · rw [ite_eq_left ix,ite_eq_right iy] at same
    exact False.elim (a_fresh_representative_never_collides_with_an_actual_supported_occurrence table _ (same ▸ ix))
  · rw [ite_eq_right ix,ite_eq_left iy] at same
    exact False.elim (a_fresh_representative_never_collides_with_an_actual_supported_occurrence table _ (same.symm ▸ iy))
  · rw [ite_eq_right ix,ite_eq_right iy] at same
    let xs := outerWitnesses table chosen
    have mx : x ∈ xs := List.mem_filter.mpr ⟨hx,decide_eq_true ix⟩
    have my : y ∈ xs := List.mem_filter.mpr ⟨hy,decide_eq_true iy⟩
    have code := congrArg Prod.fst same
    have e : xs.idxOf x = xs.idxOf y := by
      change beyond table.flatten + xs.idxOf x = beyond table.flatten + xs.idxOf y at code
      omega
    have lx := List.idxOf_lt_length_iff.mpr mx
    have ly := List.idxOf_lt_length_iff.mpr my
    have ex := List.getElem_idxOf lx
    have ey := List.getElem_idxOf ly
    have opts := congrArg (fun n => xs[n]?) e
    rw [List.getElem?_eq_getElem lx,List.getElem?_eq_getElem ly,ex,ey] at opts
    exact Option.some.inj opts

end Yulang.G21OriginalKind535.FixedEffect545
