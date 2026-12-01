import Yulang.GeneralDeclarativeI65I74G09SiblingWireProducer523

set_option maxHeartbeats 54000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508

theorem a_distinct_source_table_recovers_the_original_index_not_a_new_election523
    {p : FullProblem} (table : List (PhysicalEvent509 p))
    (confirmed : checkDistinctActualSiblingRequests523 table = true)
    (q : I72.Request) {i : Nat} {e : ActualEventCell509 p q}
    (known : readOriginalEventTable509 table q i = some e) :
    firstG09OriginalEventIndex523 table q = some i := by
  letI := requestEq509
  have unique : (table.map Sigma.fst).Nodup := of_decide_eq_true confirmed
  obtain ⟨j,f,index,read⟩ := an_addressed_original_event_is_found_by_the_independent_literal_lookup523 table q known
  have a := (physical_event_table_replays_its_whole_same_request_and_no_other509 ..).mp known
  have b := (physical_event_table_replays_its_whole_same_request_and_no_other509 ..).mp read
  have ai : (table.map Sigma.fst)[i]? = some q := by simp [List.getElem?_map,a]
  have bj : (table.map Sigma.fst)[j]? = some q := by simp [List.getElem?_map,b]
  have eq := unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp ai).choose (ai.trans bj.symm)
  exact eq.symm ▸ index

mutual
def originalG09TreeHeight523 {p q d} : OriginalSelectedTree508 p q d → Nat
  | .node _ _ children => originalG09ForestHeight523 children + 1

def originalG09ForestHeight523 {p qs ds} : OriginalSelectedForest508 p qs ds → Nat
  | .nil => 0
  | .cons first rest => max (originalG09TreeHeight523 first) (originalG09ForestHeight523 rest)
end

private theorem a_bounded_addressed_forest_can_be_assembled_exactly523 {p : FullProblem}
    (read : ReadActualEvents509 p) (fuel : Nat) (produce : I72.Request → Option TreeCode509)
    (single : ∀ q d (t : OriginalSelectedTree508 p q d), OriginalTreeAddressed509 read t →
      originalG09TreeHeight523 t ≤ fuel →
      ∃ w, produce q = some w ∧ replayOriginalTree509 read q w = some ⟨d,t⟩)
    {qs ds} (f : OriginalSelectedForest508 p qs ds)
    (addressed : OriginalForestAddressed509 read f)
    (depth : originalG09ForestHeight523 f ≤ fuel) :
    ∃ w, assembleG09ForestWire523 produce qs = some w ∧ replayOriginalForest509 read qs w = some ⟨ds,f⟩ := by
  cases f with
  | nil => exact ⟨.nil,rfl,rfl⟩
  | @cons q d qs ds first rest =>
    change max (originalG09TreeHeight523 first) (originalG09ForestHeight523 rest) ≤ fuel at depth
    obtain ⟨w,leaf,replay⟩ := single q d first addressed.1 (Nat.le_trans (Nat.le_max_left ..) depth)
    obtain ⟨v,tail,back⟩ := a_bounded_addressed_forest_can_be_assembled_exactly523
      read fuel produce single rest addressed.2 (Nat.le_trans (Nat.le_max_right ..) depth)
    exact ⟨.cons w v,by simp [assembleG09ForestWire523,leaf,tail],
      by simp [replayOriginalForest509,replay,back]⟩

theorem production_reconstructs_every_addressed_tree_with_enough_original_height523
    {p : FullProblem} (table : List (PhysicalEvent509 p))
    (confirmed : checkDistinctActualSiblingRequests523 table = true)
    (fuel : Nat) {q d} (t : OriginalSelectedTree508 p q d)
    (addressed : OriginalTreeAddressed509 (readOriginalEventTable509 table) t)
    (depth : originalG09TreeHeight523 t ≤ fuel) :
    ∃ w, produceG09TreeWire523 table fuel q = some w ∧
      replayOriginalTree509 (readOriginalEventTable509 table) q w = some ⟨d,t⟩ := by
  induction fuel generalizing q d with
  | zero => cases t; simp [originalG09TreeHeight523] at depth
  | succ fuel ih =>
    cases t with
    | node e selected children =>
      change originalG09ForestHeight523 children + 1 ≤ fuel + 1 at depth
      obtain ⟨⟨i,here⟩,childrenAddressed⟩ := addressed
      have selectedIndex := a_distinct_source_table_recovers_the_original_index_not_a_new_election523
        table confirmed q here
      obtain ⟨wire,built,replay⟩ := a_bounded_addressed_forest_can_be_assembled_exactly523
        (readOriginalEventTable509 table) fuel (produceG09TreeWire523 table fuel)
        (fun _ _ a h size => ih a h size) children childrenAddressed (by omega)
      exact ⟨.node i wire,by simp [produceG09TreeWire523,selectedIndex,here,built],
        by simp [replayOriginalTree509,here,replay]⟩

theorem production_reconstructs_every_addressed_forest_with_enough_original_height523
    {p : FullProblem} (table : List (PhysicalEvent509 p))
    (confirmed : checkDistinctActualSiblingRequests523 table = true)
    (fuel : Nat) {qs ds} (f : OriginalSelectedForest508 p qs ds)
    (addressed : OriginalForestAddressed509 (readOriginalEventTable509 table) f)
    (depth : originalG09ForestHeight523 f ≤ fuel) :
    ∃ w, produceG09ForestWire523 table fuel qs = some w ∧
      replayOriginalForest509 (readOriginalEventTable509 table) qs w = some ⟨ds,f⟩ :=
  a_bounded_addressed_forest_can_be_assembled_exactly523
    (readOriginalEventTable509 table) fuel (produceG09TreeWire523 table fuel)
    (fun _ _ t h size => production_reconstructs_every_addressed_tree_with_enough_original_height523
      table confirmed fuel t h size) f addressed depth

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
