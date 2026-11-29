import Yulang.GeneralDeclarativeI65I74G07ReadWrittenJoinPrefix510

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open GeneralDeclarations (Checked Declaration)
open GeneralDeclarativeI65 (State WrittenJoinEvent381 OriginalJoinFrame402)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessModeCoverage357 (checkDecl declaration_exact DeclarationCovered)
open GeneralDeclarativePriority321 (RootRecurs)
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)

def originalSingletonTape510 {s q rows} {d : Declaration} (whole : rows = [d])
    (pick : AuthoredCandidate s q d) : CandidateTape s q rows :=
  whole.symm ▸ .next (.matched pick) .nil

theorem exact_singleton_preserves_old_selection_and_physical_zero510 {s q rows} {d : Declaration}
    (whole : rows = [d]) (c : AuthoredCandidate s q d) :
    (originalSingletonTape510 whole c).live = [d] ∧
      (originalSingletonTape510 whole c).waits = false ∧
      StoredAt395 (originalSingletonTape510 whole c) c 0 := by
  cases whole
  exact ⟨rfl,rfl,.here c .nil⟩

def frameOfActualJoinedOrigin510 {p : FullProblem} (e : WrittenJoinEvent381 p.old.state.core)
    (f : OriginalJoinFrame402 e) (checked : Checked (authoredRegistry p.old.state.core.current))
    (covered : DeclarationCovered p.old.state.core.current.environment e.row)
    (rootClear : ¬ RootRecurs p.old.state.core.current.ordinary e.request.demand) :
    OriginalSelectedFrame509 p e.request :=
  let rowChecked := checked.2 _ (List.mem_of_getElem? f.original)
  let c : AuthoredCandidate p.old.state.core e.request e.row :=
    ⟨f.frame.inScope,covered,rowChecked.signature,.joined e.authored.head⟩
  let h := written_join_original_visible_order381 (s:=p.old.state.core) (e:=e)
  let tape := originalSingletonTape510 h c
  let tapeData := exact_singleton_preserves_old_selection_and_physical_zero510 h c
  let origin : SelectedHeadOrigin395 (row := e.row) tape :=
    ⟨c,0,f.offset,tapeData.2.2,f.fromFilter,f.original⟩
  ⟨f.frame,tape,⟨rootClear,tapeData.2.1,tapeData.1⟩,origin,rfl,rowChecked,by
    change ∀ n ∈ e.row.inputNames, (f.frame.names.input n).center = e.authored.head.actualValue
    intro n used
    have two := joined_input_names_exact399 e.authored.head
    rw [two] at used
    have centers := actual_join_frame_keeps_both_merged_centers402 f checked
    rcases List.mem_cons.mp used with rfl|last
    · exact centers.1
    · have only := List.mem_singleton.mp last
      subst n
      exact centers.2⟩

/-- A narrowly separate source route for the already known authored unary
join. It never invents a point capture, and a missing input on the
ordinary route does not create any such authored join. -/
def readActualJoinedFrame510 {p : FullProblem} (e : WrittenJoinEvent381 p.old.state.core)
    (checked : Checked (authoredRegistry p.old.state.core.current)) :
    Option (OriginalSelectedFrame509 p e.request) :=
  if safe : checkRawDemandCycle496 p.old.state.core.current.ordinary e.request.demand = false then
    if covered : checkDecl p.old.state.core.current.environment e.row = true then
      (readWrittenJoinFrame510 e).map fun f =>
        frameOfActualJoinedOrigin510 e f checked ((declaration_exact ..).mp covered)
          (fun cyclic => Bool.noConfusion (safe.symm.trans ((check_raw_demand_cycle_exact496 ..).mpr cyclic)))
    else none
  else none

theorem actual_unary_join_result_keeps_compiled_where_and_does_not_pick_new_bounds510 {p : FullProblem}
    (e : WrittenJoinEvent381 p.old.state.core) (f : OriginalJoinFrame402 e)
    (checked : Checked (authoredRegistry p.old.state.core.current))
    (safe : checkRawDemandCycle496 p.old.state.core.current.ordinary e.request.demand = false)
    (cover : checkDecl p.old.state.core.current.environment e.row = true) :
    (readActualJoinedFrame510 (p:=p) e checked).map (fun x => x.frame) = some f.frame ∧
    frameWhereKids400 f.frame = GeneralDeclarativeI65.children e.request e.demands := by
  refine ⟨?_,(actual_join_frame_keeps_exact_where402 f).2.2⟩
  simp [readActualJoinedFrame510,safe,cover,every_old_independent_written_join_has_its_original_preoutput_frame510 e f,
    frameOfActualJoinedOrigin510]

theorem actual_join_reader_respects_the_unchanged_raw_root_veto510 {p : FullProblem}
    (e : WrittenJoinEvent381 p.old.state.core) (checked : Checked (authoredRegistry p.old.state.core.current))
    (raw : checkRawDemandCycle496 p.old.state.core.current.ordinary e.request.demand = true) :
    readActualJoinedFrame510 (p:=p) e checked = none := by simp [readActualJoinedFrame510,raw]

def readActualJoinedEvent510 {p : FullProblem} (e : WrittenJoinEvent381 p.old.state.core)
    (checked : Checked (authoredRegistry p.old.state.core.current)) :
    Option (ActualEventCell509 p e.request) :=
  (readActualJoinedFrame510 (p:=p) e checked).bind realizeCheckedSelectedFrame509

theorem accepted_joined_event_keeps_the_old_authored_frame_and_its_literal_children510 {p : FullProblem}
    (e : WrittenJoinEvent381 p.old.state.core) (f : OriginalJoinFrame402 e)
    (checked : Checked (authoredRegistry p.old.state.core.current))
    (safe : checkRawDemandCycle496 p.old.state.core.current.ordinary e.request.demand = false)
    (cover : checkDecl p.old.state.core.current.environment e.row = true)
    (cell : ActualEventCell509 p e.request)
    (made : readActualJoinedEvent510 (p:=p) e checked = some cell) :
    cell.1.frame = f.frame ∧ cell.1.kids = GeneralDeclarativeI65.children e.request e.demands := by
  obtain ⟨origin,known,compiled⟩ := Option.bind_eq_some_iff.mp made
  have and := actual_unary_join_result_keeps_compiled_where_and_does_not_pick_new_bounds510 (p:=p)
    e f checked safe cover
  have same : origin.frame = f.frame := Option.some.inj (by simpa [known] using and.1)
  have eq := a_realized_catalogue_cell_has_only_its_original_frame_head_and_where_children509 origin cell compiled
  exact ⟨eq.1.trans same,eq.2.trans (same.symm ▸ and.2)⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
