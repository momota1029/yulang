import Yulang.GeneralDeclarativeI65I74G21FixedEffectDecision545

namespace Yulang.G21OriginalKind535.FixedEffect545
open Common (Occurrence)

def supportRows (table : List (List Occurrence)) : Rows :=
  fun n o => o ∈ table[n]?.getD []

def supportBits (table : List (List Occurrence)) (o : Occurrence) : Bits :=
  fun n => decide (o ∈ table[n]?.getD [])

theorem support_bits_match (table : List (List Occurrence)) (o : Occurrence) :
    Matches (supportRows table) o (supportBits table o) := by
  intro n
  simp [supportRows,supportBits]

def beyond (xs : List Occurrence) : Nat :=
  match xs with
  | [] => 0
  | x::xs => max (x.1+1) (beyond xs)

theorem beyond_is_strictly_bigger_than_each_listed_head (xs : List Occurrence) :
    ∀ o ∈ xs, o.1 < beyond xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro o h
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih o h) (Nat.le_max_right _ _)

def externalPoint (table : List (List Occurrence)) : Occurrence :=
  (beyond table.flatten,[])

def representatives (table : List (List Occurrence)) : List Occurrence :=
  externalPoint table :: table.flatten

def supportedProfiles (table : List (List Occurrence)) : List Bits :=
  (representatives table).map (supportBits table)

theorem each_index_row_is_contained_in_the_flattened_support
    (table : List (List Occurrence)) (n : Nat) (o : Occurrence)
    (h : supportRows table n o) : o ∈ table.flatten := by
  unfold supportRows at h
  cases r : table[n]? with
  | none => simp [r] at h
  | some xs =>
    exact List.mem_flatten.mpr ⟨xs,List.mem_of_getElem? r,by simpa [r] using h⟩

theorem outside_support_matches_the_empty_profile (table : List (List Occurrence)) (o : Occurrence)
    (out : o ∉ table.flatten) : supportBits table o = fun _ => false := by
  funext n
  have h : ¬ supportRows table n o := fun x => out (each_index_row_is_contained_in_the_flattened_support table n o x)
  exact Bool.eq_false_iff.mpr (fun y => h ((support_bits_match table o n).mp y))

theorem every_actual_occurrence_has_a_concrete_pattern_representative
    (table : List (List Occurrence)) (o : Occurrence) :
    ∃ w ∈ representatives table, supportBits table w = supportBits table o := by
  by_cases here : o ∈ table.flatten
  · exact ⟨o,List.Mem.tail _ here,rfl⟩
  · have out : externalPoint table ∉ table.flatten := by
      intro h
      exact Nat.lt_irrefl _ (beyond_is_strictly_bigger_than_each_listed_head _ _ h)
    exact ⟨externalPoint table,List.Mem.head _,
      (outside_support_matches_the_empty_profile _ _ out).trans (outside_support_matches_the_empty_profile _ _ here).symm⟩

theorem actual_finite_anchor_support_certifies_coverage_and_realizability
    (table : List (List Occurrence)) : ExactProfiles (supportRows table) (supportedProfiles table) := by
  constructor
  · intro o
    obtain ⟨w,hw,eq⟩ := every_actual_occurrence_has_a_concrete_pattern_representative table o
    refine ⟨supportBits table w,List.mem_map_of_mem hw,?_⟩
    rw [eq]
    exact support_bits_match table o
  · intro b hb
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨w,support_bits_match table w⟩

end Yulang.G21OriginalKind535.FixedEffect545
