import Yulang.GeneralDeclarativeI65I74G07FastIndexedWorklistC415Packet514

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

structure IndexedSccPivot515 where
  root : Nat
  forward : Std.TreeMap Nat Unit
  backward : Std.TreeMap Nat Unit

def IndexedSccPivot515.bit (p : IndexedSccPivot515) (q : Nat) : Bool :=
  (p.root == q) || ((p.forward[q]?).isSome && (p.backward[q]?).isSome)

def indexedSccPivot515 (capacity : Nat) (fw bw : DirectedAdjacencyIndex514) (root : Nat) :
    IndexedSccPivot515 :=
  let collect := fun adj => indexReachedTargets514
    ((indexedSeenReach514 (indexedStrictSuccessors514 adj root) (capacity+1)).filterMap id)
  ⟨root,collect fw,collect bw⟩

theorem indexing_only_the_real_reached_names_preserves_strict_row_membership515
    (capacity : Nat) (adj : DirectedAdjacencyIndex514) (a b : Nat) :
    ((indexReachedTargets514
      ((indexedSeenReach514 (indexedStrictSuccessors514 adj a) (capacity+1)).filterMap id))[b]?).isSome =
      (indexedStrictWorklist514 capacity adj a).contains (some b) := by
  rw [an_indexed_target_is_present_exactly_when_it_was_actually_listed514,
    indexed_seen_reach_is_exactly_the_old_reach_from_the_same_artificial_start514]
  apply Bool.eq_iff_iff.mpr
  simp only [indexedStrictWorklist514,List.contains_iff_mem,List.mem_filterMap]
  constructor
  · rintro ⟨x,h,eq⟩
    change x = some b at eq
    simpa only [eq] using h
  · intro h
    exact ⟨some b,h,rfl⟩

theorem indexed_SCC_pivot_bits_equal_the_previous_worklists_for_every_finite_input515
    (capacity : Nat) (fw bw : DirectedAdjacencyIndex514) (a b : Nat) :
    (indexedSccPivot515 capacity fw bw a).bit b = (worklistSCCRow514 capacity fw bw a).bit b := by
  simp only [indexedSccPivot515,IndexedSccPivot515.bit,worklistSCCRow514,SCCRow514.bit,
    indexing_only_the_real_reached_names_preserves_strict_row_membership515]

theorem class_buckets_preserve_the_entire_ordered_address_list_if_the_pivot_bits_agree515
    {A B : Type} (ia : Nat → A) (ib : Nat → B) (fa : A → Nat → Bool) (fb : B → Nat → Bool)
    (same : ∀ a b, fa (ia a) b = fb (ib a) b) (gas : Nat) (left : List Nat) :
    bucketRepresentatives514 ia fa gas left = bucketRepresentatives514 ib fb gas left := by
  induction gas generalizing left with
  | zero => rfl
  | succ gas ih =>
    cases left with
    | nil => rfl
    | cons q qs =>
      have exactRow := funext (same q)
      simp only [bucketRepresentatives514,exactRow,ih]

def fullIndexedSccRepresentativeTable515 (pool : List Nat) (edges : List (Nat × Nat)) :
    RawAliasRepresentativeTable513 :=
  let names := pool.eraseDups
  let fw := collectLiteralNeighbors514 edges
  let bw := collectLiteralNeighbors514 (reversedStrictSeed514 edges)
  ⟨bucketRepresentatives514 (indexedSccPivot515 names.length fw bw) IndexedSccPivot515.bit names.length names⟩

theorem indexing_SCC_pivots_preserves_even_the_original_ordered_representative_table515
    (pool : List Nat) (edges : List (Nat × Nat)) :
    fullIndexedSccRepresentativeTable515 pool edges = fullSCCRepresentativeTable514 pool edges := by
  unfold fullIndexedSccRepresentativeTable515 fullSCCRepresentativeTable514
  dsimp only
  apply congrArg RawAliasRepresentativeTable513.mk
  apply class_buckets_preserve_the_entire_ordered_address_list_if_the_pivot_bits_agree515
  exact indexed_SCC_pivot_bits_equal_the_previous_worklists_for_every_finite_input515 _ _ _

def indexedReverseSccAdjacency515 (pool : List Nat) (edges : List (Nat × Nat)) : ReverseSccAdjacency514 :=
  let tab := fullIndexedSccRepresentativeTable515 pool edges
  let labels := indexStableNatAssociation514 tab.addresses
  let f := indexedAliasAddressLookup514 labels
  let keys := (pool.map f).eraseDups
  let quotient := renameDirectedSeeds513 f edges
  ⟨labels,keys,collectLiteralNeighbors514 (reversedStrictSeed514 quotient)⟩

theorem fast_indexed_SCC_reverse_adjacency_is_exactly_the_old_full_record515
    (pool : List Nat) (edges : List (Nat × Nat)) :
    indexedReverseSccAdjacency515 pool edges = reverseSccAdjacency514 pool edges := by
  simp only [indexedReverseSccAdjacency515,reverseSccAdjacency514,
    indexing_SCC_pivots_preserves_even_the_original_ordered_representative_table515]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
