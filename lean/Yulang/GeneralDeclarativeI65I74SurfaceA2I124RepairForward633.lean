import Yulang.GeneralDeclarativeI65I74SurfaceA2I124RepairIngress633
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124RepairPhase633
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124Complete631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open SurfaceA1Goal570 (returned)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

/-- Raw original written evidence from the approved frame manufactures a
complete physical run, including a K2 report if the same ordinary scan
reaches a cycle. No candidate selection, read/grant, receipt or already
reserved projected equality is supplied by the caller. -/
theorem repaired_written_source_runs633 {f : Source2} {p : ProjectionAt} {x : RawProducer}
    {l r : Shape} (raw : RawMulti f p x l r) :
    ∃ c w, MultiReportWritten f x l r c ∧ MultiPositionsWritten f l r w ∧
      runMultiStageTwoRepairI124 f f.consumerRow = some (c,w) := by
  obtain ⟨pr,gr,rec,ann,args,sl,sr,lanes,old,wide,decl,reaches,phase⟩ := raw
  have sep := (ground_method_separation_exact633 f).mpr ⟨lanes,old,wide⟩
  obtain ⟨use,actualUse⟩ := (single_written_use_exact633 sl sr).mpr args
  have recCheck : I121.checkRecUse (recView f.shadow) = true := by simp [I121.checkRecUse,rec]
  have pp := (projection_lookup_iff f.shadow p).mpr pr
  obtain ⟨z,forgot,zRaw⟩ := rawProducer_constructs_legacy gr
  subst x
  obtain ⟨b,hb,ex⟩ := authored_producer_replays zRaw
  have root : b.base.root = (forgetProducer z).root := ex.1
  have pro : b.projection = none ↔ p.owner ≠ (forgetProducer z).root :=
    projection_absent_iff zRaw ex
  have ann' : f.shadow.recursion.annotation = z.outputName := ann
  have ra : read f.shadow b = some (expectedRead f.shadow z) := by
    simp [read_shape zRaw ex,ann']
  have fa : fresh f.shadow (expectedRead f.shadow z) = some (exactGraph f.shadow 1) := by
    simp [fresh_graph_def,expectedRead]
  let oldG := exactGraph f.shadow 1
  let g : I121.FreshGraph := {oldG with fieldSite := f.fieldSite,recCallSite := f.recCallSite}
  have ge : g.actualItem = returned f.recRow := by
    change oldG.actualItem = _
    exact freshly_solved_actual_item _ _ _ fa
  let left := port f 0 l
  let right := port f 1 r
  have ip : inputsOf f g = some [left,right] :=
    (input_ports_iff ge).mpr ⟨l,r,sl,sr,rfl⟩
  have nd (i : Nat) (d : Impl2) (h : f.rows[i]? = some (.impl d)) :
      (d.heads.flatMap Pat.vars).Nodup := by
    obtain ⟨_,_,_,_,n,_,_⟩ := decl i d h
    exact n
  let tape := actualPairTape632 f left right
  obtain ⟨o,ec⟩ := repaired_election_exists633 f left right nd reaches
  have rep : WideResultWritten f l r o := (repaired_election_exact633 f left right nd o).mp ec
  obtain ⟨ar,md,mc⟩ := (repaired_declaration_guard_exact633 f left right).mpr decl
  obtain ⟨rv,rc⟩ := raw_phase_builds_final633 root pro pr decl ec phase
  let a : I121.FreshRead := {expectedRead f.shadow z with
    grant := {(expectedRead f.shadow z).grant with useSite := use}}
  let c : NewReport := ⟨f.producerRow,f.consumerRow,b.base.root,o⟩
  let w : MultiWire := ⟨b,a,g,[left,right],tape,md,rv,inequalities (positionEqualities f)⟩
  refine ⟨c,w,⟨rfl,rfl,root,rep⟩,exact_written_wire_ports633 rfl rfl rfl,?_⟩
  rw [repaired_run_factored633]
  simp only [sep,bne_self_eq_false,Bool.not_true,Bool.or_self,Bool.false_eq_true,ite_false,
    actualUse,Option.bind_eq_bind,Option.bind_some,recCheck,pp,hb,ra,fa]
  change (do
    let xs ← inputsOf f g
    let ts := (List.range f.rows.length).filterMap (matchingSeat f xs)
    let o ← inspectResult xs ts
    if !validMultiArities f then none else
      let md ← ts.mapM (meta2WithUniqueMembersI124 f)
      let reserve ← repairedFinal633 f p b ts o
      some (⟨f.producerRow,f.consumerRow,b.base.root,o⟩,
        ⟨b,a,g,xs,ts,md,reserve,inequalities (positionEqualities f)⟩)) = some (c,w)
  change inspectResult [left,right] tape = some o at ec
  change tape.mapM (meta2WithUniqueMembersI124 f) = some md at mc
  change repairedFinal633 f p b tape o = some rv at rc
  simp only [ip,Option.bind_eq_bind,Option.bind_some,show (List.range f.rows.length).filterMap
    (matchingSeat f [left,right]) = tape from rfl,ec,ar,Bool.not_true,Bool.false_eq_true,
    ite_false,mc,rc,c,w]

/-- Forward implication of the separately fixed stage-2 proposition:
each exact canonical UTF-8 original and its independent raw witness
gives an accepted report and full wire satisfying their written conclusions. -/
theorem repaired_stage_two_forward633 (bytes : ByteArray) (q : Nat) (f : Source2)
    (can : CanonicalMulti bytes q f) (p : ProjectionAt) (x : RawProducer) (l r : Shape)
    (raw : RawMulti f p x l r) :
    ∃ c w,MultiReportWritten f x l r c ∧ MultiPositionsWritten f l r w ∧
      checkMultiStageTwoRepairI124 bytes q c w = true := by
  obtain ⟨c,w,report,ports,run⟩ := repaired_written_source_runs633 raw
  refine ⟨c,w,report,ports,?_⟩
  simp [checkMultiStageTwoRepairI124,decode_trial_exact_for_raw632 can raw,can.2.1,run]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
