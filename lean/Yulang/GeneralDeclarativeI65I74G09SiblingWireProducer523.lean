import Yulang.GeneralDeclarativeI65I74G09SiblingPassDeterminacy523

set_option maxHeartbeats 42000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508

def firstG09OriginalEventIndex523 {p : FullProblem}
    (table : List (PhysicalEvent509 p)) (q : I72.Request) : Option Nat :=
  table.findIdx? (fun row => eqOriginalWhereDemand523 row.1 q)

theorem a_computed_original_event_index_reads_the_exact_whole_request523
    {p : FullProblem} (table : List (PhysicalEvent509 p)) (q : I72.Request) {i : Nat}
    (found : firstG09OriginalEventIndex523 table q = some i) :
    ∃ e, readOriginalEventTable509 table q i = some e := by
  obtain ⟨inside,eq,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  have got := List.getElem?_eq_getElem (l:=table) inside
  generalize h : table[i] = cell at eq got
  obtain ⟨request,event⟩ := cell
  have same : request = q :=
    (original_where_demand_compare_iff_same_occurrence_and_all_fields523 ..).mp eq
  have index : table[i]? = some ⟨request,event⟩ := got
  subst request
  exact ⟨event,(physical_event_table_replays_its_whole_same_request_and_no_other509 ..).mpr index⟩

theorem an_addressed_original_event_is_found_by_the_independent_literal_lookup523
    {p : FullProblem} (table : List (PhysicalEvent509 p)) (q : I72.Request)
    {i : Nat} {e : ActualEventCell509 p q} (known : readOriginalEventTable509 table q i = some e) :
    ∃ j f, firstG09OriginalEventIndex523 table q = some j ∧ readOriginalEventTable509 table q j = some f := by
  have origin := (physical_event_table_replays_its_whole_same_request_and_no_other509 ..).mp known
  let j := table.findIdx (fun x => eqOriginalWhereDemand523 x.1 q)
  have found : firstG09OriginalEventIndex523 table q = some j :=
    List.findIdx?_eq_some_of_exists
      (show ∃ x ∈ table, eqOriginalWhereDemand523 x.1 q from
        ⟨⟨q,e⟩,List.mem_of_getElem? origin,(original_where_demand_compare_iff_same_occurrence_and_all_fields523 ..).mpr rfl⟩)
  obtain ⟨f,read⟩ := a_computed_original_event_index_reads_the_exact_whole_request523 table q found
  exact ⟨j,f,found,read⟩

def assembleG09ForestWire523 (build : I72.Request → Option TreeCode509) :
    List I72.Request → Option ForestCode509
  | [] => some .nil
  | q :: rest => do
    let tree ← build q
    let forest ← assembleG09ForestWire523 build rest
    pure (.cons tree forest)

/-- Build a tree from the unchanged independent catalogue. A missing
event or an exhausted height bound is not a negative candidate. -/
def produceG09TreeWire523 {p : FullProblem} (table : List (PhysicalEvent509 p)) :
    Nat → I72.Request → Option TreeCode509
  | 0, _ => none
  | fuel+1, q => do
    let slot ← firstG09OriginalEventIndex523 table q
    let cell ← readOriginalEventTable509 table q slot
    let kids ← assembleG09ForestWire523 (produceG09TreeWire523 table fuel) cell.1.kids
    pure (.node slot kids)

abbrev produceG09ForestWire523 {p : FullProblem} (table : List (PhysicalEvent509 p)) (fuel : Nat) :=
  assembleG09ForestWire523 (produceG09TreeWire523 table fuel)

def produceG09SiblingPassWire523 {p : FullProblem} (table : List (PhysicalEvent509 p)) (fuel : Nat)
    (owner : I72.Request) (ownerSlot whereIdx : Nat) : Option ForestCode509 := do
  let parent ← readOriginalEventTable509 table owner ownerSlot
  let focus ← parent.1.kids[whereIdx]?
  if eqOriginalWhereDemand523 focus p.root then
    produceG09ForestWire523 table fuel (parent.1.kids.eraseIdx whereIdx)
  else none

private theorem assembled_g09_forest_replays523 {p : FullProblem} (read : ReadActualEvents509 p)
    (build : I72.Request → Option TreeCode509)
    (verified : ∀ q c, build q = some c → ∃ t, replayOriginalTree509 read q c = some t)
    (qs : List I72.Request) (c : ForestCode509)
    (built : assembleG09ForestWire523 build qs = some c) :
    ∃ f, replayOriginalForest509 read qs c = some f := by
  induction qs generalizing c with
  | nil =>
    have same : .nil = c := Option.some.inj built
    subst c
    exact ⟨⟨[],.nil⟩,rfl⟩
  | cons q qs ih =>
    obtain ⟨a,h,more⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨b,k,same⟩ := Option.bind_eq_some_iff.mp more
    have shape : .cons a b = c := Option.some.inj same
    subst c
    obtain ⟨⟨d,t⟩,hit⟩ := verified q a h
    obtain ⟨⟨ds,forest⟩,tail⟩ := ih b k
    exact ⟨⟨d :: ds,.cons t forest⟩,by simp [replayOriginalForest509,hit,tail]⟩

theorem every_generated_g09_sibling_tree_wire_replays_at_the_same_source523
    {p : FullProblem} (table : List (PhysicalEvent509 p)) (fuel : Nat)
    (q : I72.Request) (wire : TreeCode509) (built : produceG09TreeWire523 table fuel q = some wire) :
    ∃ t, replayOriginalTree509 (readOriginalEventTable509 table) q wire = some t := by
  induction fuel generalizing q wire with
  | zero => cases built
  | succ n ih =>
    obtain ⟨slot,_,body⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨⟨event,selected⟩,read,kids⟩ := Option.bind_eq_some_iff.mp body
    obtain ⟨forest,found,finished⟩ := Option.bind_eq_some_iff.mp kids
    have wireIs : .node slot forest = wire := Option.some.inj finished
    subst wire
    obtain ⟨⟨ds,trees⟩,back⟩ := assembled_g09_forest_replays523
      (readOriginalEventTable509 table) (produceG09TreeWire523 table n) ih event.kids forest found
    exact ⟨⟨.node event.frame.decl.id ds,.node event selected trees⟩,by simp [replayOriginalTree509,read,back]⟩

theorem every_generated_g09_sibling_pass_reads_all_other_original_children523
    {p : FullProblem} (table : List (PhysicalEvent509 p)) (fuel : Nat)
    (owner : I72.Request) (ownerSlot whereIdx : Nat) (wire : ForestCode509)
    (built : produceG09SiblingPassWire523 table fuel owner ownerSlot whereIdx = some wire) :
    ∃ rows, readG09SiblingRows523 (readOriginalEventTable509 table) owner ownerSlot whereIdx wire = some rows ∧
      OriginalG09SiblingRows523 (readOriginalEventTable509 table) owner ownerSlot whereIdx rows := by
  obtain ⟨parent,ownerAt,more⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨focus,childAt,last⟩ := Option.bind_eq_some_iff.mp more
  by_cases eq : eqOriginalWhereDemand523 focus p.root = true
  · have finished : produceG09ForestWire523 table fuel (parent.1.kids.eraseIdx whereIdx) = some wire := by
      simpa only [eq,ite_true] using last
    obtain ⟨forest,replayed⟩ := assembled_g09_forest_replays523 (readOriginalEventTable509 table)
      (produceG09TreeWire523 table fuel)
      (every_generated_g09_sibling_tree_wire_replays_at_the_same_source523 table fuel)
      _ _ finished
    have found : readG09SiblingRows523 (readOriginalEventTable509 table)
        owner ownerSlot whereIdx wire = some (originalForestRows509 forest.2) := by
      simp [readG09SiblingRows523,ownerAt,childAt,eq,replayed]
    exact ⟨_,found,a_read_g09_sibling_pass_has_all_other_literal_children_and_exact_original_rows523
      (readOriginalEventTable509 table) owner ownerSlot whereIdx wire _ found⟩
  · simp [eq] at last

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
