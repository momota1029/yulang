import Yulang.GeneralDeclarativeI65I74SurfaceA2I126RawLemmas635

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open SurfaceA1Goal570 (returned)

set_option maxHeartbeats 1800000

theorem written_source_runs635 {f : Source2} {p : ProjectionAt} {x : RawProducer}
    {l r : Shape} (raw : RawAuthored635 f p x l r) :
    ∃ c w, AnswerWritten635 f p x l r c w ∧ run635 f f.consumerRow = some (c,w) := by
  obtain ⟨pr,gr,rec,ann,args,sl,sr,lanes,old,wide,decl⟩ := raw
  have sep := (ground_method_separation_exact633 f).mpr ⟨lanes,old,wide⟩
  obtain ⟨use,actualUse⟩ := (single_written_use_exact633 sl sr).mpr args
  have recCheck : I121.checkRecUse (recView f.shadow) = true := by simp [I121.checkRecUse,rec]
  have pp := (projection_lookup_iff f.shadow p).mpr pr
  obtain ⟨z,forgot,zRaw⟩ := rawProducer_constructs_legacy gr
  subst x
  obtain ⟨b,hb,ex⟩ := authored_producer_replays zRaw
  have root : b.base.root = (forgetProducer z).root := ex.1
  have pro : b.projection = none ↔ p.owner ≠ (forgetProducer z).root := projection_absent_iff zRaw ex
  have ann' : f.shadow.recursion.annotation = z.outputName := ann
  have ra : read f.shadow b = some (expectedRead f.shadow z) := by simp [read_shape zRaw ex,ann']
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
  let out := inspectResult [left,right] tape
  let phase := out.bind (repairedFinal633 f p b tape)
  have rep : ElectionWritten635 f l r out := (election_written_exact635 f left right nd out).mp rfl
  obtain ⟨ar,md,mc⟩ := (repaired_declaration_guard_exact633 f left right).mpr decl
  let a : I121.FreshRead := {expectedRead f.shadow z with
    grant := {(expectedRead f.shadow z).grant with useSite := use}}
  let c : Report635 := ⟨f.producerRow,f.consumerRow,b.base.root,out⟩
  let w : Wire635 := ⟨b,a,g,[left,right],tape,md,phase⟩
  refine ⟨c,w,⟨rfl,rfl,root,rep,ports_written635 rfl rfl,
    phase_written_exact635 (l := left) (r := right) root pro pr decl⟩,?_⟩
  unfold run635
  simp only [sep,bne_self_eq_false,Bool.not_true,Bool.or_self,Bool.false_eq_true,ite_false,
    actualUse,Option.bind_eq_bind,Option.bind_some,recCheck,pp,hb,ra,fa]
  change (do
    let xs ← inputsOf f g
    if !validMultiArities f then none else
      let ts := (List.range f.rows.length).filterMap (matchingSeat f xs)
      let md ← ts.mapM (meta2WithUniqueMembersI124 f)
      let e := inspectResult xs ts
      let ph := e.bind (repairedFinal633 f p b ts)
      some (⟨f.producerRow,f.consumerRow,b.base.root,e⟩,
        ⟨b,a,g,xs,ts,md,ph⟩)) = some (c,w)
  change tape.mapM (meta2WithUniqueMembersI124 f) = some md at mc
  simp only [ip,Option.bind_eq_bind,Option.bind_some,ar,Bool.not_true,Bool.false_eq_true,
    ite_false,show (List.range f.rows.length).filterMap (matchingSeat f [left,right]) =
      tape from rfl,mc,c,w,out,phase]

/-- Reverse the actual replay without a candidate, projection or slot
premise. Preserve the independently reconstructed tape for the B proof. -/
theorem replay_recovers_written635 {f : Source2} {q : Nat} {c : Report635} {w : Wire635}
    (run : run635 f q = some (c,w)) :
    q = f.consumerRow ∧ ∃ p x l r, RawAuthored635 f p x l r ∧ AnswerWritten635 f p x l r c w ∧
      w.inputs = [port f 0 l,port f 1 r] ∧
      w.visits = actualPairTape632 f (port f 0 l) (port f 1 r) := by
  unfold run635 at run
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
    if !validMultiArities f then none else
      let tape := (List.range f.rows.length).filterMap (matchingSeat f xs)
      let md ← tape.mapM (meta2WithUniqueMembersI124 f)
      let e := inspectResult xs tape
      let ph := e.bind (repairedFinal633 f p b tape)
      some (⟨f.producerRow,f.consumerRow,b.base.root,e⟩,
        ⟨b,a,g,xs,tape,md,ph⟩)) = some (c,w) at run
  obtain ⟨xs,inputs,run⟩ := Option.bind_eq_some_iff.mp run
  have ge : g.actualItem = returned f.recRow := freshly_solved_actual_item f ar oldG fgp
  obtain ⟨l,r,hl,hr,rfl⟩ := (input_ports_iff ge).mp inputs
  let lport := port f 0 l
  let rport := port f 1 r
  let tape := actualPairTape632 f lport rport
  have arity : validMultiArities f = true := by
    cases eq : validMultiArities f
    · simp [eq] at run
    · rfl
  simp only [arity,Bool.not_true,Bool.false_eq_true,ite_false] at run
  obtain ⟨md,mc,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨hc,hw⟩ := Prod.mk.inj (Option.some.inj run)
  subst c
  subst w
  have decl : WrittenDecls635 f :=
    (repaired_declaration_guard_exact633 f lport rport).mp ⟨arity,⟨md,mc⟩⟩
  have nd (i : Nat) (d : Impl2) (h : f.rows[i]? = some (.impl d)) :
      (d.heads.flatMap Pat.vars).Nodup := by
    obtain ⟨_,_,_,_,n,_,_⟩ := decl i d h
    exact n
  have rep : ElectionWritten635 f l r (inspectResult [lport,rport] tape) :=
    (election_written_exact635 f lport rport nd _).mp rfl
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
  have pro : b.projection = none ↔ p.owner ≠ x.root := projection_absent_iff zw ex
  exact ⟨qe,p,x,l,r,⟨pr,legacyProducer_recovers_raw zw,rcUse,ann,args,hl,hr,gs,old,new,decl⟩,
    ⟨rfl,rfl,root,rep,ports_written635 rfl rfl,
      phase_written_exact635 (l := lport) (r := rport) root pro pr decl⟩,rfl,rfl⟩

theorem written_only_i126_holds635 : ScopedWrittenOnlyMultiI126635 := by
  intro bytes q
  constructor
  · intro f can p x l r auth
    obtain ⟨c,w,report,run⟩ := written_source_runs635 auth
    exact ⟨c,w,report,by simp [check635,written_decoder635 can auth,can.2.1,run]⟩
  · intro c w hc
    have ok : (decodeTrial bytes >>= fun f => run635 f q) = some (c,w) :=
      of_decide_eq_true hc
    obtain ⟨f,decode,run⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨eq,p,x,l,r,raw,reported,_,_⟩ := replay_recovers_written635 run
    exact ⟨f,p,x,l,r,eq ▸ decoded_trial_source_is_canonical633 decode,raw,reported⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
