import Yulang.GeneralDeclarativeI65I74G09SiblingAutomaticEntry523

set_option maxHeartbeats 50000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508

/-- Moving only typed retained equations leaves the source event, its
actual declaration and its original where children unchanged. This is
not permission to transport across changes in the old source state. -/
def retargetG09OriginalCell523 {p : FullProblem} {q : I72.Request}
    (added : List (RetainedEquation p.state.base))
    (actual : ActualEventCell509 p q) : ActualEventCell509 (appendExactRows509 p added) q :=
  ⟨actual.1,⟨actual.2.tape,actual.2.picked,actual.2.origin,actual.2.ordinal,
    actual.2.head,actual.2.node,actual.2.safeRaw⟩⟩

def retargetG09OriginalEventReader523 {p : FullProblem}
    (added : List (RetainedEquation p.state.base)) (read : ReadActualEvents509 p) :
    ReadActualEvents509 (appendExactRows509 p added) :=
  fun q i => (read q i).map (retargetG09OriginalCell523 added)

def retargetG09PhysicalTable523 {p : FullProblem}
    (added : List (RetainedEquation p.state.base)) (table : List (PhysicalEvent509 p)) :
    List (PhysicalEvent509 (appendExactRows509 p added)) :=
  table.map (fun row => ⟨row.1,retargetG09OriginalCell523 added row.2⟩)

theorem source_table_lookup_commutes_with_an_exact_retained_only_append523
    {p : FullProblem} (added : List (RetainedEquation p.state.base))
    (table : List (PhysicalEvent509 p)) :
    readOriginalEventTable509 (retargetG09PhysicalTable523 added table) =
      retargetG09OriginalEventReader523 added (readOriginalEventTable509 table) := by
  funext q i
  letI := requestEq509
  cases h : table[i]? with
  | none => simp [readOriginalEventTable509,retargetG09OriginalEventReader523,
      retargetG09PhysicalTable523,List.getElem?_map,h]
  | some row =>
    obtain ⟨whereAt,actual⟩ := row
    by_cases same : whereAt = q
    · subst whereAt
      simp [readOriginalEventTable509,retargetG09OriginalEventReader523,
        retargetG09PhysicalTable523,List.getElem?_map,h]
    · simp [readOriginalEventTable509,retargetG09OriginalEventReader523,
        retargetG09PhysicalTable523,List.getElem?_map,h,same]

mutual
theorem moving_only_retained_rows_keeps_every_addressed_source_tree523
    {p : FullProblem} (added : List (RetainedEquation p.state.base)) {read : ReadActualEvents509 p}
    {q d} (t : OriginalSelectedTree508 p q d) (h : OriginalTreeAddressed509 read t) :
    OriginalTreeAddressed509 (retargetG09OriginalEventReader523 added read) (moveSelectedTree509 added t) := by
  cases t with
  | node e selected children =>
    obtain ⟨⟨i,atRow⟩,cover⟩ := h
    refine ⟨⟨i,?_⟩,moving_only_retained_rows_keeps_every_addressed_source_forest523
      added children cover⟩
    unfold retargetG09OriginalEventReader523
    rw [atRow]
    rfl

theorem moving_only_retained_rows_keeps_every_addressed_source_forest523
    {p : FullProblem} (added : List (RetainedEquation p.state.base)) {read : ReadActualEvents509 p}
    {qs ds} (f : OriginalSelectedForest508 p qs ds) (h : OriginalForestAddressed509 read f) :
    OriginalForestAddressed509 (retargetG09OriginalEventReader523 added read) (moveSelectedForest509 added f) := by
  cases f with
  | nil => trivial
  | cons first rest =>
    exact ⟨moving_only_retained_rows_keeps_every_addressed_source_tree523 added first h.1,
      moving_only_retained_rows_keeps_every_addressed_source_forest523 added rest h.2⟩
end

theorem a_retained_only_append_cannot_relocate_the_original_where_slice_or_its_written_rows523
    {p : FullProblem} (added : List (RetainedEquation p.state.base)) {read : ReadActualEvents509 p}
    {owner : I72.Request} {ownerSlot whereIdx : Nat} {rows : List (RetainedEquation p.state.base)}
    (good : OriginalG09SiblingRows523 read owner ownerSlot whereIdx rows) :
    OriginalG09SiblingRows523 (retargetG09OriginalEventReader523 added read) owner ownerSlot whereIdx rows := by
  obtain ⟨parent,hit,focus,ds,forest,seen,rfl⟩ := good
  refine ⟨retargetG09OriginalCell523 added parent,?_,focus,ds,moveSelectedForest509 added forest,
    moving_only_retained_rows_keeps_every_addressed_source_forest523 added forest seen,
    (moving_forest_preserves_original_physical_rows509 added forest).symm⟩
  simp [retargetG09OriginalEventReader523,hit]

theorem the_original_sibling_table_can_reproduce_the_same_batch_after_installing_only_its_fresh_rows523
    {p : FullProblem} (table : List (PhysicalEvent509 p))
    {owner : I72.Request} {ownerSlot whereIdx : Nat} {rows : List (RetainedEquation p.state.base)}
    (known : OriginalG09SiblingRows523 (readOriginalEventTable509 table) owner ownerSlot whereIdx rows) :
    OriginalG09SiblingRows523
      (readOriginalEventTable509 (retargetG09PhysicalTable523 (novelG09Rows523 p rows) table))
      owner ownerSlot whereIdx rows ∧
    PhysicalBatchAlreadyRetained523 (applyNovelG09Rows523 p rows) rows := by
  constructor
  · rw [source_table_lookup_commutes_with_an_exact_retained_only_append523]
    exact a_retained_only_append_cannot_relocate_the_original_where_slice_or_its_written_rows523 _ known
  · exact the_same_source_rows_are_all_represented_after_one_actual_append523 p rows

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
