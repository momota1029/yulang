import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereSeedReplay580

set_option maxRecDepth 19000
set_option maxHeartbeats 17000000

/-! The positive seed actually has a candidate and a nonempty GD1
prepared declaration table before old head compilation is attempted. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.ReadySeed580
open SurfaceA1Goal570.Positive Seed577 SeedReplay580 RawHandoff578 Authors580 StaticGate580
open PreparedDeclarations463 (CheckedTable HeadAddress readOriginalHead readPrecheckedHead)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)

private theorem seed_registry_declared :
    (Replay578.viaTape seedFile 10).map (fun s => s.bundle.declarations) =
      some [a0,a1,a2,a3] := by
  rw [Replay578.actual_tape_computation_formula _ _ _ seed_scope seed_call]
  decide +kernel

theorem actual_seed_registry_retains_real_child_candidates_and_flags
    {p : TypedPrefix} {s : Stage}
    (ls : Lower578.lower (Emit574.emittedTape seedFile 10) = some s)
    (es : ExactStage seedFile 10 seedCall p s) :
    s.bundle.declarations = [a0,a1,a2,a3] ∧ certifiedRows s = [a0,a1,a2,a3] := by
  have via : Replay578.viaTape seedFile 10 = some s := by
    unfold Replay578.viaTape
    rw [show Emit574.emit seedFile 10 = some (Emit574.emittedTape seedFile 10) from rfl]
    exact ls
  have dl := seed_registry_declared
  rw [via] at dl
  have declared : s.bundle.declarations = [a0,a1,a2,a3] := Option.some.inj dl
  have summary := Replay578.seed_computes_the_four_actual_certified_rows
  rw [via] at summary
  have flags := congrArg (List.map (fun row : Nat × Nat × String × Bool => row.2.2.2))
    (Option.some.inj summary)
  simp only [Replay578.bodySummary,List.map_map] at flags
  have fs : s.registry.map RegistryReceipt.certified = [true,true,true,true] := flags
  have filtered : s.registry.filter (·.certified) = s.registry := by
    apply List.filter_eq_self.mpr
    intro r member
    have x : r.certified ∈ s.registry.map (·.certified) := List.mem_map_of_mem member
    rw [fs] at x
    simpa using x
  refine ⟨declared,?_⟩
  unfold certifiedRows
  rw [filtered,←es.bundleDeclarations]
  exact declared

theorem actual_child_seat_is_present_checked_and_then_compilation_is_absent :
    ∃ (t : Tape) (p : TypedPrefix) (s : Stage),
      Emit574.emit seedFile 10 = some t ∧ Lower576.lower t = some p ∧ Lower578.lower t = some s ∧
      let problem := pendingProblem p s 5 seedReceipt
      let addr : HeadAddress := ⟨0,0⟩
      (GeneralDeclarativeI65.visible problem.old.state.core problem.old.root)[0]? = some a0 ∧
      a0.head[0]? = some (.app (key 0) []) ∧
      problem.old.root.demand.arguments[0]?.map GeneralDeclarativeWhere319.Capture.center = some 43 ∧
      (∃ gd : CheckedTable problem.old.state.core.current, gd.rows = [a0,a1,a2,a3] ∧
        a0 ∈ gd.rows ∧ readPrecheckedHead (p := problem.old) gd addr = none) ∧
      readOriginalHead problem.old addr = none := by
  let t := Emit574.emittedTape seedFile 10
  have ht := Emit574.executable_tape_has_every_original_field seed_scope seed_call
  obtain ⟨p,s,lp,_,ls,es⟩ := Lower578.exact_lower_of_source seed_scope seed_call ht
  have pair := actual_seed_registry_retains_real_child_candidates_and_flags ls es
  let problem := pendingProblem p s 5 seedReceipt
  let addr : HeadAddress := ⟨0,0⟩
  have visible : (GeneralDeclarativeI65.visible problem.old.state.core problem.old.root)[0]? = some a0 := by
    change (s.bundle.declarations.filter (fun d => d.role == key 2))[0]? = some a0
    rw [pair.1]
    rfl
  have absent : readOriginalHead problem.old addr = none := by
    have blocked := old_original_head_cannot_exist_at_any_actual_static_position es
      problem.old rfl (fun _ => rfl)
    cases got : readOriginalHead problem.old addr with
    | none => rfl
    | some head => exact False.elim (blocked ⟨head⟩)
  obtain ⟨gd,table⟩ := es.prepared problem.old.state.core.current rfl rfl
  have rows : gd.rows = [a0,a1,a2,a3] := table.trans pair.2
  refine ⟨t,p,s,rfl,lp,ls,visible,rfl,rfl,⟨gd,rows,?_,?_⟩,absent⟩
  · rw [rows]
    exact List.mem_cons_self
  · unfold readPrecheckedHead
    rw [absent]
    rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.ReadySeed580
