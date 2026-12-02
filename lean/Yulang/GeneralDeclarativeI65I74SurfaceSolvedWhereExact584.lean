import Yulang.GeneralDeclarativeI65I74SurfaceSolvedWhereScan584

/-! Completion of the unchanged C583 proposition. Readback exactness
and graph correctness are supplied by separate prior constructions. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace SolvedWhere583

open S3.NominalWhere579 (Receipt Original read)
open SolvedView583
open CommonRoleGraphBisimulation (regular_at_exact)

theorem the_two_physical_slots_remain_distinct (a : ValueComponent)
    (unique : Function.Injective a.physical) : a.itemSlot ≠ a.retSlot := by
  intro bad
  have ai : a.physical itemNode = a.itemSlot := rfl
  have ar : a.physical retNode = a.retSlot := rfl
  exact (show itemNode ≠ retNode by decide) (unique (ai.trans (bad.trans ar.symm)))

theorem independently_written_probe_at_the_exact_point
    {f : File} {q : Nat} {c : Call} {a : ValueComponent} {x : Receipt}
    (orig : Original f q c x) (point : x.pointSlot = a.itemSlot)
    (unique : Function.Injective a.physical) :
    WrittenProbe f q c a (fromKnownCache a) (expectedProbe a x) := by
  exact ⟨orig,rfl,point,rfl,rfl,(fun bad => the_two_physical_slots_remain_distinct a unique (point.symm.trans bad)),
    all_actual_solved_nodes_read_the_same_written_field a itemNode,
    all_actual_solved_nodes_read_the_same_written_field a retNode,
    physical_item_has_no_direct_cycle a,written_return_has_a_nonempty_actual_cycle a,
    item_is_the_same_regular_observation_as_the_cyclic_return a,
    (regular_at_exact ..).mp (existing_regular_graph_checker_reads_the_item_as_recursive a)⟩

theorem written_probe_has_exactly_the_original_data
    {f : File} {q : Nat} {c : Call} {a : ValueComponent} {s : Scheme} {b : Probe}
    (orig : WrittenProbe f q c a s b) :
    b = expectedProbe a b.receipt := by
  obtain ⟨_,fromSlot,_,field,target,_,_,_,_,_,_,_⟩ := orig
  cases b
  simp_all [expectedProbe]

theorem exact_source_read_and_solver_certify_every_probe
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix} {r : RecTyping}
    (sc : SyntaxScope f) (ca : CallAt f q c) (em : Emit574.emit f q = some t)
    (raw : WrittenPayload f q c t p r) :
    let a := componentOfPrefix p r
    let s := fromKnownCache a
    ∃ xs : List Receipt, read t = some xs ∧
      scanWrittenSolvedWhere t = some (a,xs.map (expectedProbe a)) ∧
      ∀ b, b ∈ xs.map (expectedProbe a) ↔ WrittenProbe f q c a s b := by
  obtain ⟨t0,xs,em0,_,readXs,exactXs⟩ :=
    S3.NominalWhere579.Complete580.every_actual_source_has_exact_position_readback f q c sc ca
  have same : t0 = t := Option.some.inj (em0.symm.trans em)
  subst t0
  let a := componentOfPrefix p r
  have unique := component_of_written_payload_has_distinct_physical_nodes raw
  have allPoints : ∀ x ∈ xs, x.pointSlot = a.itemSlot := by
    intro x mem
    obtain ⟨_,_,_,_,_,_,point,_⟩ := (exactXs x).mp mem
    exact point.trans raw.prefixExact.exactOccurrence.itemSlot.symm
  refine ⟨xs,readXs,?_,?_⟩
  · unfold scanWrittenSolvedWhere
    rw [written_source_executes_the_real_solver raw]
    change (read t).bind (fun ys =>
        (ys.mapM (recognizeProbe a (fromKnownCache a))).bind (fun ps => some (a,ps))) = _
    rw [readXs]
    change (xs.mapM (recognizeProbe a (fromKnownCache a))).bind (fun ps => some (a,ps)) = _
    rw [recognize_all_probes_in_the_original_order a xs allPoints]
    rfl
  · intro b
    constructor
    · intro mem
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
      exact independently_written_probe_at_the_exact_point ((exactXs x).mp hx) (allPoints x hx) unique
    · intro h
      have hx := (exactXs b.receipt).mpr h.1
      exact List.mem_map.mpr ⟨b.receipt,hx,(written_probe_has_exactly_the_original_data h).symm⟩

theorem unchanged_surface_solved_where_goal_holds : SurfaceSolvedWhereGoal583 := by
  refine ⟨scanWrittenSolvedWhere,?_⟩
  intro f q c t p r sc ca em raw
  obtain ⟨xs,observed,ran,every⟩ := exact_source_read_and_solver_certify_every_probe sc ca em raw
  let a := componentOfPrefix p r
  refine ⟨a,fromKnownCache a,xs.map (expectedProbe a),ran,
    actual_source_operand_selects_the_exact_written_receipt raw,rfl,rfl,rfl,rfl,
    actual_solver_gives_the_regular_principal_solution a,?_,every⟩
  have erased : (xs.map (expectedProbe a)).map Probe.receipt = xs := by
    clear observed ran every
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,ih,expectedProbe]
  rw [erased]
  exact observed

end SolvedWhere583
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
