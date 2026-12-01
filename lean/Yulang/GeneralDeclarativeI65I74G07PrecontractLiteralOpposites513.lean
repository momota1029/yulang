import Yulang.GeneralDeclarativeI65I74G07LiftExactQuotientWalks513

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph Contained Walk lookup run)

def actualTwoWaySeedEdges513 (old : List (Nat × Nat)) : List (Nat × Nat) :=
  old.filter fun e => old.contains (e.2,e.1)

theorem a_literal_mutual_merge_has_both_original_directed_seeds513 (old : List (Nat × Nat)) (a b : Nat) :
    (a,b) ∈ actualTwoWaySeedEdges513 old ↔ lookup old a b = true ∧ lookup old b a = true := by
  simp only [actualTwoWaySeedEdges513,List.mem_filter,lookup,List.contains_iff_mem]

private theorem literal_merge_edges_only_use_actual_finite_names513
    (pool : List Nat) (old : List (Nat × Nat)) (supported : Contained (lookup old) pool) :
    ∀ e ∈ actualTwoWaySeedEdges513 old, e.1 ∈ pool ∧ e.2 ∈ pool := by
  rintro ⟨a,b⟩ edge
  exact supported a b ((a_literal_mutual_merge_has_both_original_directed_seeds513 ..).mp edge).1

private theorem generated_mutual_merges_are_backed_by_original_actual_walk513
    (old : List (Nat × Nat)) {a b : Nat}
    (rel : GeneratedAliasConnections513 (actualTwoWaySeedEdges513 old) a b) :
    a = b ∨ Walk (lookup old) a b := by
  induction rel with
  | refl a => exact .inl rfl
  | forward hit => exact .inr (.step ((a_literal_mutual_merge_has_both_original_directed_seeds513 ..).mp hit).1)
  | backward hit => exact .inr (.step ((a_literal_mutual_merge_has_both_original_directed_seeds513 ..).mp hit).2)
  | trans _ _ first last =>
    rcases first with rfl|p
    · exact last
    rcases last with rfl|q
    · exact .inr p
    · exact .inr (.along p q)

def precontractLiteralDirectedNames513 (pool : List Nat) (old : List (Nat × Nat)) :
    RawAliasRepresentativeTable513 :=
  collectAliasClassesFromEdges513 pool.eraseDups (actualTwoWaySeedEdges513 old)

theorem precontracted_literal_classes_admit_real_original_walks_in_both_directions513
    (pool : List Nat) (old : List (Nat × Nat)) (supported : Contained (lookup old) pool) :
    WalkSoundClasses513 (precontractLiteralDirectedNames513 pool old).lookup (lookup old) := by
  intro a b same
  have dedup : Contained (lookup old) pool.eraseDups := fun a b e =>
    ⟨List.mem_eraseDups.mpr (supported a b e).1,List.mem_eraseDups.mpr (supported a b e).2⟩
  exact generated_mutual_merges_are_backed_by_original_actual_walk513 old
    ((class_labels_read_exactly_the_equivalence_generated_by_all_processed_literal_edges513
      pool.eraseDups (actualTwoWaySeedEdges513 old)
      (literal_merge_edges_only_use_actual_finite_names513 _ _ dedup) a b).mp same)

theorem precontracted_literal_names_store_exactly_one_label_per_actual_name513
    (pool : List Nat) (old : List (Nat × Nat)) :
    (precontractLiteralDirectedNames513 pool old).addresses.length = pool.eraseDups.length :=
  the_incremental_alias_result_has_one_row_per_retained_name513 _ _

def precontractLiteralDirectedTable513 (pool : List Nat) (old : List (Nat × Nat)) : DirectedClassTable513 :=
  let labels := precontractLiteralDirectedNames513 pool old
  let classes := (pool.map labels.lookup).eraseDups
  let smallSeeds := renameDirectedSeeds513 labels.lookup old
  ⟨labels,classes,materializeClosedPairs512 classes (lookup smallSeeds)⟩

theorem precontracting_only_written_opposites_then_closing_exactly_preserves_every_directed_bit513
    (pool : List Nat) (old : List (Nat × Nat)) (supported : Contained (lookup old) pool) :
    (precontractLiteralDirectedTable513 pool old).read = run pool (lookup old) := by
  change (fun a b => lookup (materializeClosedPairs512
    ((pool.map (precontractLiteralDirectedNames513 pool old).lookup).eraseDups)
    (lookup (renameDirectedSeeds513 (precontractLiteralDirectedNames513 pool old).lookup old)))
    ((precontractLiteralDirectedNames513 pool old).lookup a)
    ((precontractLiteralDirectedNames513 pool old).lookup b)) = _
  rw [materializing_then_reading_expected_pair_data_is_exactly_the_old_closure512]
  exact closing_only_the_quotient_preserves_the_original_strict_closure_for_every_pair513
    pool _ old supported (precontracted_literal_classes_admit_real_original_walks_in_both_directions513 _ _ supported)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
