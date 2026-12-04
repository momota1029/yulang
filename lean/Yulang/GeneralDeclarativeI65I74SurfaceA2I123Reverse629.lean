import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Forward629
import Yulang.GeneralDeclarativeI65I74SurfaceA2I123ProduceOrigin629

set_option linter.unusedSimpArgs false
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123

private theorem bind_phase (f : Source) (b : GroundRelease) (vs : List Inspection)
    (rs : List I121.Return) {A : Type} (finish : I121.Outcome × Option Reservation → Option A) :
    (phaseRun f b vs rs).bind finish =
      if rs.isEmpty then
        if b.projection.isNone then none else
          (selected (tape f (.root f.consumer.method))).bind (fun k => finish (.kept k,none))
      else
        if b.projection.isSome then none else
          (unique (vs.filterMap Inspection.reservation)).bind (fun q => finish (.rejectedK2,some q)) := by
  unfold phaseRun
  cases he : rs.isEmpty <;> cases hp : b.projection <;>
    simp [he,hp,Option.bind_assoc]

theorem actual_replay_recovers_source {f : Source} {q : Nat} {c : Report} {w : Wire}
    (h : replay f q = some (c,w)) :
    q = f.consumerRow ∧ ∃ x, Authored f c x ∧ ExactWire f x w := by
  unfold replay at h
  have closed : q = f.consumerRow ∧ I121.WrittenRecUse (recView f) := by
    by_cases bad : (q != f.consumerRow || !I121.checkRecUse (recView f)) = true
    · simp [bad] at h
    · have b : (q != f.consumerRow || !I121.checkRecUse (recView f)) = false := by
        cases he : (q != f.consumerRow || !I121.checkRecUse (recView f)) <;> simp_all
      simpa [Bool.or_eq_false_iff,bne_eq_false_iff_eq,I121.checkRecUse] using b
  obtain ⟨qeq,names⟩ := closed
  have recTest : I121.checkRecUse (recView f) = true := by simp [I121.checkRecUse,names]
  simp only [qeq,recTest,bne_self_eq_false,Bool.not_true,Bool.or_self,Bool.false_eq_true,ite_false] at h
  obtain ⟨p,pp,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,bb,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r,rr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g,gg,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vs,ir,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x,xWritten,xExact⟩ := actual_producer_has_origin bb
  have cmd := read_shape xWritten xExact
  have typed : f.recursion.annotation = x.outputName := by
    by_cases yes : f.recursion.annotation = x.outputName
    · exact yes
    · simp [cmd,yes] at rr
  have readEq : expectedRead f x = r := Option.some.inj (by simpa [cmd,typed] using rr)
  subst r
  have graphEq : exactGraph f 1 = g := Option.some.inj
    (by simpa [fresh_graph_def,expectedRead] using gg)
  subst g
  obtain ⟨ds,dm,ins⟩ := executed_demands_are_authored ir
  subst vs
  let returns := writtenReturns f b.base.issuer ds
  have exactReturn := actual_returns_match_written f p b.base.issuer ds dm
  change _ = some (c,w) at h
  rw [exactReturn] at h
  let pack : I121.Outcome × Option Reservation → Option (Report × Wire) := fun y =>
    some (⟨f.producerRow,f.consumerRow,b.base.root,y.1⟩,
      ⟨b,expectedRead f x,exactGraph f 1,tape f (.root f.consumer.method),
        ds.map Prod.snd,returns,y.2⟩)
  have hh : (phaseRun f b (ds.map Prod.snd) returns).bind pack =
      some (c,w) := by
    rw [bind_phase]
    exact h
  obtain ⟨⟨out,blocked⟩,ph,vis⟩ := Option.bind_eq_some_iff.mp hh
  have cw := Option.some.inj vis
  have cEq := (Prod.mk.inj cw).1
  have wEq := (Prod.mk.inj cw).2
  let e : SourceEvidence := ⟨p,x,ds,blocked⟩
  have saved := xExact
  obtain ⟨root,_,_,_,_,_,_,_,_,_,iss,_,pr,_⟩ := saved
  have phase : PhaseWritten f e out := actual_phase_recovers_source f e b dm pr out _ ph
  refine ⟨qeq,e,?_,?_⟩
  · refine ⟨(projection_lookup_iff f p).mp pp,xWritten,names,typed ,?_,?_,?_,dm,?_⟩
    · exact (congrArg Report.producer cEq).symm
    · exact (congrArg Report.consumer cEq).symm
    · exact (congrArg Report.root cEq).symm.trans root
    · exact (congrArg Report.outcome cEq) ▸ phase
  · rw [←wEq]
    refine ⟨xExact,expected_read_exact f x,⟨rfl,rfl,I121.expected_graph_exact _⟩,
      tape_exact f _,rfl,?_,rfl⟩
    simp only [returns,writtenReturns,iss,e]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
