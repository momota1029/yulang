import Yulang.GeneralDeclarativeI65I74G07C415ReadOriginalBodies511

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (ClosedRows ClosedParent ClosedChild VerifiedClosed ClosedWire readRows415
  readParent415 readChild415 replayClosed415 query415)
open List410 (ExactEscapeWire checkExactEscape exact_escape_refutes_raw_root_K2410)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open GeneralDeclarativeGraphRows321 (observed)
open OpenTail414 (checkRawSiteCycle496 checkRawDemandCycle496 check_raw_demand_cycle_exact496)

theorem independently_discovered_parent_is_every_old_accepted_parent511
    {s q} {a : ClosedRows s q} (j : Nat) (w : ExactEscapeWire) (v : ClosedParent a)
    (old : readParent415 a j w = some v) : discoverClosedParent511 a = some v := by
  unfold readParent415 at old
  obtain ⟨c,read,old⟩ := Option.bind_eq_some_iff.mp old
  dsimp only at old
  by_cases escaped : checkExactEscape s.core.current.ordinary a.intSlot w = true
  · rw [dite_eq_left escaped] at old
    have safe := exact_escape_refutes_raw_root_K2410 escaped
    have test := (existing_raw_site_test_is_clear_exactly_without_the_original_cycle511 ..).mpr safe
    have source := original_singleton_candidate_replays_the_old_physical_declaration_without_ordinal511 read
    have same : readParentBodyFromSafeCandidate511 a c safe = some v := old
    simpa [discoverClosedParent511,source,test] using same
  · rw [dite_eq_right escaped] at old
    contradiction

theorem independently_discovered_child_is_every_old_accepted_child511
    {s q} {a : ClosedRows s q} {p : ClosedParent a} (j : Nat) (w : ExactEscapeWire) (v : ClosedChild p)
    (old : readChild415 p j w = some v) : discoverClosedChild511 p = some v := by
  unfold readChild415 at old
  obtain ⟨c,read,old⟩ := Option.bind_eq_some_iff.mp old
  dsimp only at old
  by_cases escaped : checkExactEscape s.core.current.ordinary a.strSlot w = true
  · rw [dite_eq_left escaped] at old
    have safe := exact_escape_refutes_raw_root_K2410 escaped
    have test := (existing_raw_site_test_is_clear_exactly_without_the_original_cycle511 ..).mpr safe
    have source := original_singleton_candidate_replays_the_old_physical_declaration_without_ordinal511 read
    have same : readChildBodyFromSafeCandidate511 p c safe = some v := old
    simpa [discoverClosedChild511,source,test] using same
  · rw [dite_eq_right escaped] at old
    contradiction

theorem existing_raw_demand_test_is_clear_exactly_without_the_original_root_cycle511
    (s : I72.State) (q : I72.Request) :
    checkRawDemandCycle496 s.core.current.ordinary q.demand = false ↔ ¬ RootCycle s q := by
  have e : checkRawDemandCycle496 s.core.current.ordinary q.demand = true ↔ RootCycle s q :=
    check_raw_demand_cycle_exact496 .. 
  cases h : checkRawDemandCycle496 s.core.current.ordinary q.demand <;> simp_all

/-- No source index, role result, old escape proof or proposed tail is an
input to this read. It returns the already known narrow legacy judgment. -/
def discoverOldClosedSelection511 (p : Problem) : Option (VerifiedClosed p) :=
  let cur := p.state.core.current.ordinary
  if rootClear : checkRawDemandCycle496 cur p.root.demand = false then do
    let rows ← discoverClosedRows511 p
    let parent ← discoverClosedParent511 rows
    let child ← discoverClosedChild511 parent
    if childClear : checkRawDemandCycle496 cur (query415 p.root parent.childRole rows.residual).demand = false then
      some ⟨rows,parent,child,(existing_raw_demand_test_is_clear_exactly_without_the_original_root_cycle511 ..).mp rootClear,
        (existing_raw_demand_test_is_clear_exactly_without_the_original_root_cycle511 ..).mp childClear⟩
    else none
  else none

theorem opening_raw_cycle_blocks_the_new_legacy_reader_without_changing_the_old_rule511
    (p : Problem) (raw : RootCycle p.state p.root) :
    discoverOldClosedSelection511 p = none := by
  have old := (check_raw_demand_cycle_exact496 p.state.core.current.ordinary p.root.demand).mpr raw
  simp [discoverOldClosedSelection511,old]

theorem discovery_reproduces_every_old_verified_C415_source_object511
    (p : Problem) (w : ClosedWire) (v : VerifiedClosed p) (ran : replayClosed415 p w = some v) :
    discoverOldClosedSelection511 p = some v := by
  have root := (existing_raw_demand_test_is_clear_exactly_without_the_original_root_cycle511 ..).mpr v.rootSafe
  have rest := (existing_raw_demand_test_is_clear_exactly_without_the_original_root_cycle511 ..).mpr v.childSafe
  have rows := old_concrete_closed_rows_are_executable_without_the_old_wire_indices511 p v.rows
  unfold replayClosed415 at ran
  obtain ⟨a,_,selected⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at selected
  by_cases rootChecked : checkExactEscape p.state.core.current.ordinary a.root w.rootEscape = true
  · rw [dite_eq_left rootChecked] at selected
    by_cases childChecked : checkExactEscape p.state.core.current.ordinary a.residual w.childEscape = true
    · rw [dite_eq_left childChecked] at selected
      obtain ⟨parent,par,selected⟩ := Option.bind_eq_some_iff.mp selected
      obtain ⟨child,chi,endRead⟩ := Option.bind_eq_some_iff.mp selected
      cases Option.some.inj endRead
      have realParent := independently_discovered_parent_is_every_old_accepted_parent511 _ _ _ par
      have realChild := independently_discovered_child_is_every_old_accepted_child511 _ _ _ chi
      simp [discoverOldClosedSelection511,root,rows,realParent,realChild,rest]
    · rw [dite_eq_right childChecked] at selected
      contradiction
  · rw [dite_eq_right rootChecked] at selected
    contradiction

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
