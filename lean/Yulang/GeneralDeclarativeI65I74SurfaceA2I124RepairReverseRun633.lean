import Yulang.GeneralDeclarativeI65I74SurfaceA2I124RepairForward633

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open SurfaceA1Goal570 (returned)

set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false

/-- Reversing the approved semantic execution on a decoded source
recovers the raw declarations, both physical arguments and the independent
result. This does not assume that the decoded source is already canonical. -/
theorem repaired_run_recovers_raw633 {f : Source2} {q : Nat} {c : NewReport} {w : MultiWire}
    (run : runMultiStageTwoRepairI124 f q = some (c,w)) :
    q = f.consumerRow ∧ ∃ p x l r,RawMulti f p x l r ∧
      MultiReportWritten f x l r c ∧ MultiPositionsWritten f l r w := by
  rw [repaired_run_factored633] at run
  have qe : q = f.consumerRow := by by_cases eq : q = f.consumerRow <;> simp [eq] at *
  have sep : validGroundSeparation f = true := by
    cases eq : validGroundSeparation f
    · simp [qe,eq] at run
    · rfl
  simp only [qe,sep,bne_self_eq_false,Bool.not_true,Bool.or_self,Bool.false_eq_true,ite_false] at run
  obtain ⟨use,useRan,run⟩ := Option.bind_eq_some_iff.mp run
  have recOk : I121.checkRecUse (recView f.shadow) = true := by
    cases eq : I121.checkRecUse (recView f.shadow)
    · simp [eq] at run
    · rfl
  simp only [recOk,Bool.not_true,Bool.false_eq_true,ite_false] at run
  obtain ⟨p,pp,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨b,bp,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨ar,arp,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨oldG,fgp,run⟩ := Option.bind_eq_some_iff.mp run
  let g : I121.FreshGraph := {oldG with fieldSite := f.fieldSite,recCallSite := f.recCallSite}
  let a : I121.FreshRead := {ar with grant := {ar.grant with useSite := use}}
  change (do
    let xs ← inputsOf f g
    let ts := (List.range f.rows.length).filterMap (matchingSeat f xs)
    let o ← inspectResult xs ts
    if !validMultiArities f then none else
      let md ← ts.mapM (meta2WithUniqueMembersI124 f)
      let reserve ← repairedFinal633 f p b ts o
      some (⟨f.producerRow,f.consumerRow,b.base.root,o⟩,
        ⟨b,a,g,xs,ts,md,reserve,inequalities (positionEqualities f)⟩)) = some (c,w) at run
  obtain ⟨xs,inputs,run⟩ := Option.bind_eq_some_iff.mp run
  have ge : g.actualItem = returned f.recRow := freshly_solved_actual_item f ar oldG fgp
  obtain ⟨l,r,hl,hr,rfl⟩ := (input_ports_iff ge).mp inputs
  let lport := port f 0 l
  let rport := port f 1 r
  let tape := actualPairTape632 f lport rport
  obtain ⟨o,oc,run⟩ := Option.bind_eq_some_iff.mp run
  have arity : validMultiArities f = true := by
    cases eq : validMultiArities f
    · simp [eq] at run
    · rfl
  simp only [arity,Bool.not_true,Bool.false_eq_true,ite_false] at run
  obtain ⟨md,mc,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨res,rc,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨hc,hw⟩ := Prod.mk.inj (Option.some.inj run)
  subst c
  subst w
  have decl := (repaired_declaration_guard_exact633 f lport rport).mp ⟨arity,⟨md,mc⟩⟩
  have nd (i : Nat) (d : Impl2) (h : f.rows[i]? = some (.impl d)) :
      (d.heads.flatMap Pat.vars).Nodup := by
    obtain ⟨_,_,_,_,n,_,_⟩ := decl i d h
    exact n
  have rep : WideResultWritten f l r o := (repaired_election_exact633 f lport rport nd o).mp oc
  have visible : (∃ i,PairMatch f l r i) ∨ RawCycleAtPosition f l r := by
    cases o with
    | rejectedK2 => exact Or.inr rep
    | kept j => exact Or.inl ⟨j,rep.2.1⟩
    | ambiguous =>
      obtain ⟨_,i,j,ne,hi,hj⟩ := rep
      exact Or.inl ⟨i,hi⟩
  obtain ⟨z,zw,ex⟩ := actual_producer_has_origin bp
  let x := forgetProducer z
  have ann : f.recursion.annotation = x.outputName := by
    have ann' : f.shadow.recursion.annotation = z.outputName := by
      by_cases h : f.shadow.recursion.annotation = z.outputName
      · exact h
      · simp [read_shape zw ex,h] at arp
    exact ann'
  have rcUse : I121.WrittenRecUse (recView f.shadow) := by simpa [I121.checkRecUse] using recOk
  have args := (single_written_use_exact633 hl hr).mp ⟨use,useRan⟩
  have ⟨gs,old,new⟩ := (ground_method_separation_exact633 f).mp sep
  have pr := (projection_lookup_iff f.shadow p).mp pp
  have root : b.base.root = x.root := ex.1
  have phase : RawProjectionPhase f p x l r := final_recovers_raw_phase633 root pr decl rc
  exact ⟨qe,p,x,l,r,⟨pr,legacyProducer_recovers_raw zw,rcUse,ann,args,hl,hr,gs,old,new,
    decl,visible,phase⟩,⟨rfl,rfl,root,rep⟩,exact_written_wire_ports633 rfl rfl rfl⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
