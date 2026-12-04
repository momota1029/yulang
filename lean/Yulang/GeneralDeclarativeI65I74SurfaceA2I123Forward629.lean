import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Phase629
import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Read629

set_option linter.unusedSimpArgs false
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123

theorem composed_authored_replay {f : Source} {c : Report} {x : SourceEvidence}
    (h : Authored f c x) :
    ∃ w, ExactWire f x w ∧ replay f f.consumerRow = some (c,w) := by
  obtain ⟨one,prod,rec,typed,cp,cq,cr,dem,phase⟩ := h
  have selectP := (projection_lookup_iff f x.projection).mpr one
  obtain ⟨base,bRun,bEx⟩ := authored_producer_replays prod
  have gRead : read f base = some (expectedRead f x.producer) := by
    simp [read_shape prod bEx,typed]
  have gExact : ExactFreshGraph f (exactGraph f 1) := by
    refine ⟨rfl,rfl,?_⟩
    exact I121.expected_graph_exact _
  have gRun : fresh f (expectedRead f x.producer) = some (exactGraph f 1) :=
    fresh_graph_def f _
  have sRun := written_demands_replay f x.projection 1 x.demands dem
  let i := base.base.issuer
  let rr := writtenReturns f i x.demands
  have rMatch : ((x.demands.map Prod.snd).flatMap Inspection.points).filterMap
    (I121.returnAt (exactGraph f 1) i) = rr := actual_returns_match_written f x.projection i x.demands dem
  have iEq : i = ⟨f.producerRow,x.producer.root⟩ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,iss,_,_,_⟩ := bEx
    exact iss
  have pEq : base.projection = x.producer.projected := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,proj,_⟩ := bEx
    exact proj
  have runPhase := authored_phase_order f x base dem pEq c.outcome phase i
  let w : Wire := ⟨base,expectedRead f x.producer,exactGraph f 1,
    tape f (.root f.consumer.method),x.demands.map Prod.snd,rr,x.blocked⟩
  refine ⟨w,⟨bEx,expected_read_exact _ _,gExact,tape_exact f _,rfl,?_,rfl⟩,?_⟩
  · change writtenReturns f i x.demands =
      (List.flatMap (fun z => z.snd.points) x.demands).filterMap
        (I121.writtenReturn (recView f) ⟨f.producerRow,x.producer.root⟩)
    rw [iEq]
    rfl
  have recTest : I121.checkRecUse (recView f) = true := by simp [I121.checkRecUse,rec]
  unfold replay
  simp only [recTest,Bool.not_true,bne_self_eq_false,Bool.or_self,Bool.false_eq_true,ite_false,
    selectP,Option.bind_eq_bind,Option.bind_some,bRun,gRead,gRun,sRun]
  rw [rMatch]
  have root : base.base.root = x.producer.root := bEx.1
  have cEq : (⟨f.producerRow,f.consumerRow,base.base.root,c.outcome⟩ : Report) = c := by
    cases c
    simp_all
  let pack : I121.Outcome × Option Reservation → Option (Report × Wire) := fun v =>
    some (⟨f.producerRow,f.consumerRow,base.base.root,v.1⟩,
      ⟨base,expectedRead f x.producer,exactGraph f 1,tape f (.root f.consumer.method),
        x.demands.map Prod.snd,rr,v.2⟩)
  have hp : (phaseRun f base (x.demands.map Prod.snd) rr).bind pack = some (c,w) := by
    rw [runPhase]
    exact congrArg some (Prod.ext cEq rfl)
  unfold phaseRun at hp
  cases e : rr.isEmpty <;> cases b : base.projection <;>
    simp only [e,b,Bool.false_eq_true,ite_false,ite_true,Option.isNone_none,Option.isNone_some,
      Option.isSome_none,Option.isSome_some,Option.bind_none,Option.bind_some,Option.bind_eq_bind,
      Option.pure_def,Option.bind_assoc,pack] at hp ⊢ <;> exact hp

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
