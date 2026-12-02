import Yulang.GeneralDeclarativeI65I74SurfaceS3RawHandoff578
import Yulang.GeneralDeclarativeI65I74SurfaceS3Replay578

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.HandoffReplay578
open SurfaceA1Goal570.Positive Seed577 MethodRivals573
open RawHandoff578
open SourceSupport502 (AuthoredEquationEvent561 AuthoredRows561)
open PreparedDeclarations463 (CheckedTable)

/-- Retrieve the actual entity that contains the ordinary three-slot
source prefix, before considering a where capture or old input read. -/
theorem seed_has_old_context_and_three_positioned_authors :
    ∃ s, Lower578.lower tape = some s ∧
      withWrittenRoot typedPrefix s = some (atWrittenRoot typedPrefix s 5) ∧
      SourceContext seedFile 10 seedCall (atWrittenRoot typedPrefix s 5) ∧
      ∃ a : List (AuthoredEquationEvent561 (atWrittenRoot typedPrefix s 5)),
        a.map (fun e => (e.rawOrdinal,e.row.left)) = [(0,42),(1,43),(2,37)] ∧
        AuthoredRows561 a = typedPrefix.equations ∧
        ∃ t : CheckedTable (current typedPrefix s), t.rows = [a0,a1,a2,a3] := by
  obtain ⟨_,known,hp0,ep0⟩ := seed_uses_actual_S1_and_S2
  obtain ⟨p,s,hp,ep,hs,es⟩ := Lower578.exact_lower_of_source seed_scope seed_call known
  have same : p = typedPrefix := Option.some.inj (hp.symm.trans hp0)
  subst p
  have root : RootRole seedFile seedCall 5 "ShowPack" := rfl
  obtain ⟨build,cx⟩ := old_source_context_after_unique_written_root ep0 es root
  obtain ⟨authors,rows,ord,_⟩ := authored_equations_exact es 5
  refine ⟨s,hs,build,cx,authors,?_,rows,?_⟩
  · have eq := congrArg (List.map (fun (e : GeneralDeclarativeHead320.Equation × Nat) =>
        (e.2,e.1.left))) ord
    simp only [List.map_map] at eq
    exact eq
  · obtain ⟨t,read⟩ := es.prepared (current typedPrefix s) rfl rfl
    refine ⟨t,read.trans ?_⟩
    have sread : Replay578.viaTape seedFile 10 = some s := by
      simp [Replay578.viaTape, seed_uses_actual_S1_and_S2.1, hs]
    have exact := Replay578.actual_tape_computation_formula _ _ _ seed_scope seed_call
    rw [sread] at exact
    have reduction (u : Stage) : Replay578.afterOriginalRead seedFile 10 seedCall = some u →
        certifiedRows u = [a0,a1,a2,a3] := by
      intro hu
      have concrete : ∃ v, Replay578.afterOriginalRead seedFile 10 seedCall = some v ∧
          certifiedRows v = [a0,a1,a2,a3] := by
        refine ⟨_,rfl,?_⟩
        rfl
      obtain ⟨v,hv,checked⟩ := concrete
      have same := Option.some.inj (hu.symm.trans hv)
      rwa [same]
    exact reduction s exact.symm

theorem two_written_roles_keep_static_stage_without_old_root :
    ∃ t p s, Emit574.emit fileWithTwoMethodRoles 11 = some t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some s ∧
      ExactStage fileWithTwoMethodRoles 11 actualCall p s ∧ withWrittenRoot p s = none := by
  have sc := both_written_roles_are_in_scope_before_selection.1
  have hc := both_written_roles_are_in_scope_before_selection.2.1
  let t := Emit574.emittedTape fileWithTwoMethodRoles 11
  obtain ⟨p,s,hp,ep,hs,es⟩ := Lower578.exact_lower_of_source sc hc
    (Emit574.executable_tape_has_every_original_field sc hc : ExactTape fileWithTwoMethodRoles 11 actualCall t)
  refine ⟨t,p,s,rfl,hp,hs,es,no_old_root_choice ep ?_ s⟩
  intro i n hn
  have bad : [(5,"ShowPack"),(9,"Spare")] = [(i,n)] :=
    both_written_roles_are_in_scope_before_selection.2.2.symm.trans hn
  have impossible := congrArg List.length bad
  simp at impossible

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.HandoffReplay578
