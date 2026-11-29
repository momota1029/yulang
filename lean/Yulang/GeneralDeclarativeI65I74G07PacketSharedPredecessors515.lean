import Yulang.GeneralDeclarativeI65I74G07FastIndexedWorklistC415Packet514

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open SplitEscape446 (mask)

abbrev StrictPredecessorIndex515 := Std.TreeMap Nat (Std.TreeMap Nat Unit)

/-- `key` is the class used as the target. Iteration starts before any real edge. -/
def predecessorIndexForClass515 (d : ReverseSccAdjacency514) (key : Nat) : Std.TreeMap Nat Unit :=
  indexReachedTargets514 ((indexedSeenReach514 (indexedStrictSuccessors514 d.backward key)
    (d.quotientKeys.eraseDups.length + 1)).filterMap id)

def sharedPredecessorKeys515 (d : ReverseSccAdjacency514) (names : List Nat) : List Nat :=
  (names.map d.label).eraseDups

def sharedStrictPredecessorRows515 (d : ReverseSccAdjacency514) (names : List Nat) :
    StrictPredecessorIndex515 :=
  indexStableNatAssociation514 ((sharedPredecessorKeys515 d names).map
    fun key => (key, predecessorIndexForClass515 d key))

theorem each_shared_predecessor_row_is_exactly_its_unique_class_search515
    (d : ReverseSccAdjacency514) (names : List Nat) (key : Nat) :
    (sharedStrictPredecessorRows515 d names)[key]? =
      if key ∈ sharedPredecessorKeys515 d names then some (predecessorIndexForClass515 d key)
      else none := by
  unfold sharedStrictPredecessorRows515
  rw [tree_index_reads_the_same_first_original_association_even_with_repeats514]
  induction sharedPredecessorKeys515 d names with
  | nil => simp
  | cons a as ih =>
    by_cases same : key = a
    · subst a
      simp
    · simp [List.lookup,ih,same,beq_eq_false_iff_ne.mpr same]

/-- The fallback is not evaluated when a row is present. -/
def cachedPredecessorTargets515 (d : ReverseSccAdjacency514) (cache : StrictPredecessorIndex515)
    (key : Nat) : Std.TreeMap Nat Unit :=
  match cache[key]? with
  | some found => found
  | none => predecessorIndexForClass515 d key

theorem cached_predecessors_always_return_the_actual_class_targets515
    (d : ReverseSccAdjacency514) (names : List Nat) (key : Nat) :
    cachedPredecessorTargets515 d (sharedStrictPredecessorRows515 d names) key =
      predecessorIndexForClass515 d key := by
  unfold cachedPredecessorTargets515
  rw [each_shared_predecessor_row_is_exactly_its_unique_class_search515]
  by_cases hit : key ∈ sharedPredecessorKeys515 d names <;> simp [hit]

theorem every_rank_name_has_its_predecessor_search_precomputed515
    (d : ReverseSccAdjacency514) (names : List Nat) (n : Nat) (member : n ∈ names) :
    (sharedStrictPredecessorRows515 d names)[d.label n]? =
      some (predecessorIndexForClass515 d (d.label n)) := by
  have hit : d.label n ∈ sharedPredecessorKeys515 d names :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨n,member,rfl⟩)
  simp [each_shared_predecessor_row_is_exactly_its_unique_class_search515,hit]

/-- Rebuild the mask in this site's order; strict predecessor rows alone are shared. -/
def exactRankMaskWithSharedSearch515 (d : ReverseSccAdjacency514) (cache : StrictPredecessorIndex515)
    (names : List Nat) (target : Nat) : Nat :=
  let predecessors := cachedPredecessorTargets515 d cache (d.label target)
  mask names fun a => (a == target) || (predecessors[d.label a]?).isSome

theorem sharing_class_searches_preserves_every_mask_in_every_site_order515
    (d : ReverseSccAdjacency514) (sourceNames siteOrder : List Nat) (target : Nat) :
    exactRankMaskWithSharedSearch515 d (sharedStrictPredecessorRows515 d sourceNames) siteOrder target =
      fastOneClassRankMask514 siteOrder d target := by
  unfold exactRankMaskWithSharedSearch515
  rw [cached_predecessors_always_return_the_actual_class_targets515]
  rfl

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
