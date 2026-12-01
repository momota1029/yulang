import Yulang.GeneralDeclarativeI65I74G09SiblingObservableReplay523

set_option maxHeartbeats 54000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508

private theorem assembly_from_observed_trees_exists523 {p : FullProblem} (read : ReadActualEvents509 p)
    (fuel : Nat) (build : I72.Request → Option TreeCode509)
    (step : ∀ q d (t : OriginalSelectedTree508 p q d), OriginalTreeAddressed509 read t →
      originalG09TreeHeight523 t ≤ fuel → ∃ w, build q = some w)
    {qs ds} (f : OriginalSelectedForest508 p qs ds)
    (original : OriginalForestAddressed509 read f) (short : originalG09ForestHeight523 f ≤ fuel) :
    ∃ w, assembleG09ForestWire523 build qs = some w := by
  cases f with
  | nil => exact ⟨.nil,rfl⟩
  | @cons q d qs ds t rest =>
    change max (originalG09TreeHeight523 t) (originalG09ForestHeight523 rest) ≤ fuel at short
    obtain ⟨a,one⟩ := step q d t original.1 (Nat.le_trans (Nat.le_max_left ..) short)
    obtain ⟨b,many⟩ := assembly_from_observed_trees_exists523 read fuel build step rest original.2
      (Nat.le_trans (Nat.le_max_right ..) short)
    exact ⟨.cons a b,by simp [assembleG09ForestWire523,one,many]⟩

theorem enough_original_height_can_build_from_an_observationally_equal_event_table523
    {p : FullProblem} (table : List (PhysicalEvent509 p))
    (verified : checkG09TableObservations523 table = true)
    (fuel : Nat) {q d} (t : OriginalSelectedTree508 p q d)
    (original : OriginalTreeAddressed509 (readOriginalEventTable509 table) t)
    (short : originalG09TreeHeight523 t ≤ fuel) :
    ∃ wire, produceG09TreeWire523 table fuel q = some wire := by
  induction fuel generalizing q d with
  | zero => cases t; simp [originalG09TreeHeight523] at short
  | succ fuel ih =>
    cases t with
    | node e picked forest =>
      obtain ⟨⟨slot,atEvent⟩,atForest⟩ := original
      obtain ⟨chosen,actual,index,found⟩ :=
        an_addressed_original_event_is_found_by_the_independent_literal_lookup523 table q atEvent
      have coherent := a_checked_g09_observation_table_agrees_across_independently_read_proofs523 table verified
      have same : actual.1.kids = e.kids := (coherent q chosen slot actual ⟨e,picked⟩ found atEvent).2.1
      have k : originalG09ForestHeight523 forest ≤ fuel := by
        change originalG09ForestHeight523 forest + 1 ≤ fuel + 1 at short
        omega
      obtain ⟨wire,built⟩ := assembly_from_observed_trees_exists523 (readOriginalEventTable509 table) fuel
        (produceG09TreeWire523 table fuel) (fun _ _ t h d => ih t h d) forest atForest k
      exact ⟨.node chosen wire,by simp [produceG09TreeWire523,index,found,same,built]⟩

/-- A broader adapter allows several independently checked proof events
per original request when their literal observations agree exactly. -/
def produceG09ObservedSiblingPass523 {p : FullProblem}
    (table : List (PhysicalEvent509 p)) (owner : I72.Request) (ownerSlot whereIdx : Nat) :
    Option ForestCode509 :=
  if checkG09TableObservations523 table then
    produceG09SiblingPassWire523 table (g09PhysicalDepth523 table - owner.occurrence.length) owner ownerSlot whereIdx
  else none

theorem any_independently_addressed_sibling_slice_replays_its_exact_physical_observation_after_automatic_generation523
    {p : FullProblem} (table : List (PhysicalEvent509 p)) (ok : checkG09TableObservations523 table = true)
    (owner : I72.Request) (ownerSlot whereIdx : Nat) (rows : List (RetainedEquation p.state.base))
    (original : OriginalG09SiblingRows523 (readOriginalEventTable509 table) owner ownerSlot whereIdx rows) :
    ∃ wire observed,
      produceG09ObservedSiblingPass523 table owner ownerSlot whereIdx = some wire ∧
      readG09SiblingRows523 (readOriginalEventTable509 table) owner ownerSlot whereIdx wire = some observed ∧
      observed.map decodeRowWrite509 = rows.map decodeRowWrite509 := by
  have canonical := original
  obtain ⟨parent,atOwner,atFocus,ds,f,atForest,recordRows⟩ := canonical
  have bound := every_actually_read_event_has_at_most_the_original_table_depth523 table atOwner
  have other := actual_addressed_forest_height_is_bounded_at_its_literal_level523 table f atForest
    (owner.occurrence.length+1) (by omega)
    (fun child atRow => any_literal_where_child_has_exactly_one_more_occurrence_component523 parent.1 child
      (List.mem_of_mem_eraseIdx atRow))
  let fuel := g09PhysicalDepth523 table - owner.occurrence.length
  obtain ⟨wire,built⟩ := assembly_from_observed_trees_exists523 (readOriginalEventTable509 table)
    fuel (produceG09TreeWire523 table fuel)
    (fun _ _ t o h => enough_original_height_can_build_from_an_observationally_equal_event_table523 table ok fuel t o h)
    f atForest (by dsimp [fuel]; omega)
  have same := (original_where_demand_compare_iff_same_occurrence_and_all_fields523 p.root p.root).mpr rfl
  have readWire : produceG09SiblingPassWire523 table fuel owner ownerSlot whereIdx = some wire := by
    simp [produceG09SiblingPassWire523,atOwner,atFocus,same,built]
  obtain ⟨fst,read,back⟩ := every_generated_g09_sibling_pass_reads_all_other_original_children523
    table fuel owner ownerSlot whereIdx wire readWire
  exact ⟨wire,fst,by simp [produceG09ObservedSiblingPass523,ok,fuel,readWire],read,
    the_old_named_sibling_observations_fix_the_exact_physical_write_batch_without_proof_equality523
      (a_checked_g09_observation_table_agrees_across_independently_read_proofs523 table ok) back original⟩

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
