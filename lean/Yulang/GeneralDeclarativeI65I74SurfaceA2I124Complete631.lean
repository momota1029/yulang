import Yulang.GeneralDeclarativeI65I74SurfaceA2I124Phase631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
set_option linter.unusedSimpArgs false

/-- The final receipt stage mirrors the frozen checker: it cannot choose
the ordinary outcome. -/
def finalReservation (o : Result) (b : GroundRelease) (ms : List Inspection) :
    Option (Option Reservation) :=
  match o with
  | .rejectedK2 => if b.projection.isSome then none else
      (unique (ms.filterMap Inspection.reservation)).map some
  | _ => if b.projection.isNone || !(ms.filterMap Inspection.reservation).isEmpty
      then none else some none

private theorem factor_final {A : Type} (o : Result) (b : GroundRelease) (ms : List Inspection)
    (finish : Option Reservation → Option A) :
    ((match o with
      | .rejectedK2 => if b.projection.isSome then (none : Option (Option Reservation)).bind finish
          else ((unique (ms.filterMap Inspection.reservation)).map some).bind finish
      | _ => if b.projection.isNone || !(ms.filterMap Inspection.reservation).isEmpty
          then (none : Option (Option Reservation)).bind finish else (some none).bind finish)) =
      (finalReservation o b ms).bind finish := by
  cases o <;> cases hp : b.projection <;>
    cases he : (ms.filterMap Inspection.reservation).isEmpty <;>
    simp [finalReservation,hp,he]

private theorem run_factored (f : Source) (q : Nat) :
    run f q = (do
      if q != f.consumerRow || !I121.checkRecUse (recView f) then none else
        let p ← projectionAt f
        let b ← produce f p
        let a ← read f b
        let g ← fresh f a
        let e := early f g b.base.issuer
        let o ← earlyDecision e
        let ms ← (e.candidates.filter Seat.hit).mapM (inspectMetadata f p g)
        let blocked ← finalReservation o b ms
        some (⟨f.producerRow,q,b.base.root,o⟩,⟨b,a,g,e,ms,blocked⟩)) := by
  unfold run
  split
  · rfl
  · congr 1
    funext p
    congr 1
    funext b
    congr 1
    funext a
    congr 1
    funext g
    dsimp only
    apply congrArg (Option.bind (earlyDecision (early f g b.base.issuer)))
    funext o
    apply congrArg (Option.bind ((early f g b.base.issuer).candidates.filter Seat.hit |>.mapM (inspectMetadata f p g)))
    funext ms
    exact factor_final (A := NewReport × NewWire) o b ms (fun blocked => some
      (⟨f.producerRow,q,b.base.root,o⟩,⟨b,a,g,early f g b.base.issuer,ms,blocked⟩))

theorem safe_decision_exists {f : Source} {p : ProjectionAt} (r : Nat) (i : Issuer)
    (cover : ∀ j,HeadHit f (.root f.consumer.method) j → AdmittedAt f p j)
    (no : ∀ j, ¬ Reaches f p j) (first : ∃ j,HeadHit f (.root f.consumer.method) j) :
    ∃ o,earlyDecision (early f (exactGraph f r) i) = some o ∧ o ≠ .rejectedK2 := by
  let e := early f (exactGraph f r) i
  have eq : e.returns = [] := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨j,hj⟩ := (early_return_exists_iff r i cover).mp hn
    exact no _ hj
  obtain ⟨j,hj⟩ := first
  obtain ⟨s,hs,own⟩ := head_has_hit f j hj
  have same : e.candidates.filter Seat.hit = hits f := rfl
  change ∃ o,earlyDecision e = some o ∧ o ≠ .rejectedK2
  simp only [earlyDecision,eq,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,ite_false,same]
  cases hh : hits f with
  | nil => simp [hh] at hs
  | cons a as => cases as <;> simp

/-- Source-to-run direction: build the old ground receipt, compute the
fresh read/graph, and derive the independent ordinary decision from all
matching written heads. No report or intermediate receipt is assumed. -/
theorem rawOriginal_runs {f : Source} {p : ProjectionAt} {x : RawProducer}
    (h : RawOriginal f p x) :
    ∃ c w, ReportWritten f p x c ∧ run f f.consumerRow = some (c,w) := by
  obtain ⟨pw,xw,rec,ann,cc⟩ := h
  obtain ⟨z,erased,zw⟩ := rawProducer_constructs_legacy xw
  subst x
  obtain ⟨b,br,ex⟩ := authored_producer_replays zw
  have root : b.base.root = z.root := ex.1
  have ann' : f.recursion.annotation = z.outputName := ann
  have ar : read f b = some (expectedRead f z) := by simp [read_shape zw ex,ann']
  have gr : fresh f (expectedRead f z) = some (exactGraph f 1) := by
    simp [fresh_graph_def,expectedRead]
  let e := early f (exactGraph f 1) b.base.issuer
  have cover : ∀ j,HeadHit f (.root f.consumer.method) j → AdmittedAt f p j := cc.1
  obtain ⟨ms,mr⟩ := (metadataMap_iff_cover 1).mpr cover
  have msr : (e.candidates.filter Seat.hit).mapM (inspectMetadata f p (exactGraph f 1)) = some ms := mr
  have pp := (projection_lookup_iff f p).mpr pw
  have recTest : I121.checkRecUse (recView f) = true := by simp [I121.checkRecUse,rec]
  have build (o : Result) (q : Option Reservation)
      (er : earlyDecision e = some o) (gate : finalReservation o b ms = some q) :
      run f f.consumerRow = some
        (⟨f.producerRow,f.consumerRow,b.base.root,o⟩,⟨b,expectedRead f z,exactGraph f 1,e,ms,q⟩) := by
    simp [run_factored,recTest,pp,br,ar,gr,show early f (exactGraph f 1) b.base.issuer = e from rfl,
      er,msr,gate]

  rcases cc.2 with ⟨away,reach⟩ | ⟨owner,no,first⟩
  · have er : earlyDecision e = some .rejectedK2 :=
      (earlyDecision_iff 1 b.base.issuer cover .rejectedK2).mpr reach
    have bnone := (projection_absent_iff zw ex).mpr away
    obtain ⟨q,qr⟩ := one_metadata_reservation mr cover reach
    refine ⟨⟨f.producerRow,f.consumerRow,b.base.root,.rejectedK2⟩,
      ⟨b,expectedRead f z,exactGraph f 1,e,ms,some q⟩,⟨rfl,rfl,root,reach⟩,?_⟩
    exact build .rejectedK2 (some q) er (by simp [finalReservation,bnone,qr])
  · obtain ⟨o,er,noK⟩ := safe_decision_exists 1 b.base.issuer cover no first
    have report : ResultWritten f p o := (earlyDecision_iff 1 b.base.issuer cover o).mp er
    have bsome : b.projection ≠ none := fun h => (projection_absent_iff zw ex).mp h owner
    have resNone := (metadata_reservations_empty_iff mr cover).mpr no
    have gate : finalReservation o b ms = some none := by
      have bv : b.projection.isNone = false := by cases hb : b.projection <;> simp_all
      cases o <;> simp_all [finalReservation,bv,resNone]
    exact ⟨⟨f.producerRow,f.consumerRow,b.base.root,o⟩,
      ⟨b,expectedRead f z,exactGraph f 1,e,ms,none⟩,⟨rfl,rfl,root,report⟩,build o none er gate⟩

/-- Reverse the physical run and erase generated origin data, obtaining
only the same raw original-boundary witness used by the forward theorem. -/
theorem run_recovers_rawOriginal {f : Source} {q : Nat} {c : NewReport} {w : NewWire}
    (h : run f q = some (c,w)) :
    q = f.consumerRow ∧ ∃ p x,RawOriginal f p x ∧ ReportWritten f p x c := by
  rw [run_factored] at h
  have closed : q = f.consumerRow ∧ I121.WrittenRecUse (recView f) := by
    by_cases bad : (q != f.consumerRow || !I121.checkRecUse (recView f)) = true
    · simp [bad] at h
    · have b : (q != f.consumerRow || !I121.checkRecUse (recView f)) = false := by
        cases he : (q != f.consumerRow || !I121.checkRecUse (recView f)) <;> simp_all
      simpa [Bool.or_eq_false_iff,bne_eq_false_iff_eq,I121.checkRecUse] using b
  obtain ⟨qeq,rc⟩ := closed
  have recTest : I121.checkRecUse (recView f) = true := by simp [I121.checkRecUse,rc]
  simp only [qeq,recTest,bne_self_eq_false,Bool.not_true,Bool.or_self,Bool.false_eq_true,ite_false] at h
  obtain ⟨p,pp,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,bb,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a,ar,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g,gr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z,zw,ex⟩ := actual_producer_has_origin bb
  have readEq := read_shape zw ex
  have ann : f.recursion.annotation = z.outputName := by
    by_cases yes : f.recursion.annotation = z.outputName
    · exact yes
    · simp [readEq,yes] at ar
  have ra : expectedRead f z = a := Option.some.inj (by simpa [readEq,ann] using ar)
  subst a
  have rg : exactGraph f 1 = g := Option.some.inj
    (by simpa [fresh_graph_def,expectedRead] using gr)
  subst g
  let e := early f (exactGraph f 1) b.base.issuer
  change (do
    let o ← earlyDecision e
    let ms ← (hits f).mapM (inspectMetadata f p (exactGraph f 1))
    let blocked ← finalReservation o b ms
    some (⟨f.producerRow,f.consumerRow,b.base.root,o⟩,
      ⟨b,expectedRead f z,exactGraph f 1,e,ms,blocked⟩)) = some (c,w) at h
  obtain ⟨o,er,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ms,mr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨blocked,gate,h⟩ := Option.bind_eq_some_iff.mp h
  have pr := Prod.mk.inj (Option.some.inj h)
  rcases pr with ⟨ce,we⟩
  subst c
  subst w
  have cover := (metadataMap_iff_cover 1).mp ⟨ms,mr⟩
  have rep : ResultWritten f p o := (earlyDecision_iff 1 b.base.issuer cover o).mp er
  let x := forgetProducer z
  refine ⟨qeq,p,x,⟨(projection_lookup_iff f p).mp pp,legacyProducer_recovers_raw zw,rc,ann,
    cover,?_⟩,⟨rfl,rfl,ex.1,rep⟩⟩
  cases o with
  | rejectedK2 =>
    have none : b.projection = none := by
      cases he : b.projection with
      | none => rfl
      | some q' => simp [finalReservation,he] at gate
    exact Or.inl ⟨(projection_absent_iff zw ex).mp none,rep⟩
  | kept j =>
    have owner : p.owner = z.root := by
      by_cases hh : p.owner = z.root
      · exact hh
      · have none := (projection_absent_iff zw ex).mpr hh
        simp [finalReservation,none] at gate
    exact Or.inr ⟨owner,rep.1,j,rep.2.1⟩
  | ambiguous =>
    have owner : p.owner = z.root := by
      by_cases hh : p.owner = z.root
      · exact hh
      · have none := (projection_absent_iff zw ex).mpr hh
        simp [finalReservation,none] at gate
    obtain ⟨no,j,k,_,hj,_⟩ := rep
    exact Or.inr ⟨owner,no,j,hj⟩

/-- Soundness: accepting any claimed report and wire recovers the actual
authored source and the source-level ordinary decision. -/
theorem rawEarlyK2_repair_reverse (bytes : ByteArray) (q : Nat) (c : NewReport) (w : NewWire)
    (accepted : check bytes q c w = true) :
    ∃ f p x,Canonical bytes q f ∧ RawOriginal f p x ∧ ReportWritten f p x c := by
  obtain ⟨f,decoded,ran⟩ := Option.bind_eq_some_iff.mp (of_decide_eq_true accepted)
  obtain ⟨eq,p,x,raw,rep⟩ := run_recovers_rawOriginal ran
  refine ⟨f,p,x,?_,raw,rep⟩
  rw [eq]
  exact decoded_source_is_canonical decoded

/-- Completeness on the frozen well-formed source slice: lexical declarations
alone suffice to produce both the report and accepted physical wire. -/
theorem rawEarlyK2_repair_forward (bytes : ByteArray) (q : Nat)
    (f : Source) (h : Canonical bytes q f) (p : ProjectionAt) (x : RawProducer)
    (written : RawOriginal f p x) :
    ∃ c w, ReportWritten f p x c ∧ check bytes q c w = true := by
  obtain ⟨c,w,rp,rw⟩ := rawOriginal_runs written
  refine ⟨c,w,rp,?_⟩
  have qeq : q = f.consumerRow := h.2.1
  simp [check,canonical_bytes_decode h,qeq,rw]

/-- Both directions of the fixed stage-1 repair, with source defaults,
early ordinary demand and physical reservations computed internally.
This does not widen the ordinary input grammar to stage 2. -/
theorem scoped_canonical_raw_early_k2_repair_holds631 :
    ScopedCanonicalRawEarlyK2RepairI124 := by
  intro bytes q
  exact ⟨rawEarlyK2_repair_forward bytes q,rawEarlyK2_repair_reverse bytes q⟩

/-- On this repaired slice, acceptance still obtains the same genuine
fresh principal graph. The two ways of quantifying its returns agree
without choosing either beyond this slice. -/
theorem repaired_principal_readings_agree (f : Source) (a : I121.FreshRead)
    (round : a.round = 1) (n : Nat) :
    PerModelReturn f n ↔ CommonReturn f n :=
  k2_readings_agree_on_the_composed_fresh_principal_fragment f n a round

/-- The accepted physical wire comes from the actual round-1 solver input
and output of this checker. The canonical graph and nominal argument
read are recovered, not posited as audit premises. -/
theorem accepted_wire_has_fresh_principal_view {bytes : ByteArray} {q : Nat}
    {c : NewReport} {w : NewWire} (h : check bytes q c w = true) :
    ∃ f,Canonical bytes q f ∧ CurrentPrincipalView f w.argumentRead w.freshGraph ∧
        ExactFreshGraph f w.freshGraph ∧
        (∀ n,PerModelReturn f n ↔ CommonReturn f n) := by
  obtain ⟨f,decoded,ran⟩ := Option.bind_eq_some_iff.mp (of_decide_eq_true h)
  have rq := (run_recovers_rawOriginal ran).1
  have lex : Canonical bytes q f := by rw [rq]; exact decoded_source_is_canonical decoded
  have recovered := (run_recovers_rawOriginal ran).2
  obtain ⟨p₀,x₀,raw,_⟩ := recovered
  have rb : I121.checkRecUse (recView f) = true := by simp [I121.checkRecUse,raw.2.2.1]
  rw [run_factored] at ran
  simp only [rq,rb,bne_self_eq_false,Bool.not_true,Bool.or_self,Bool.false_eq_true,ite_false] at ran
  obtain ⟨p,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨b,bb,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨a,ar,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨g,gr,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨o,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨ms,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨opt,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  have wp := (Prod.mk.inj (Option.some.inj ran)).2
  subst w
  obtain ⟨z,zw,ex⟩ := actual_producer_has_origin bb
  have rd := read_shape zw ex
  have ann : f.recursion.annotation = z.outputName := by
    by_cases ok : f.recursion.annotation = z.outputName
    · exact ok
    · simp [rd,ok] at ar
  have ae : expectedRead f z = a := Option.some.inj (by simpa [rd,ann] using ar)
  subst a
  have round : (expectedRead f z).round = 1 := rfl
  obtain ⟨g',gr',exactG⟩ := composed_fresh_graph_exact f _ round
  have same : g' = g := Option.some.inj (gr'.symm.trans gr)
  subst g'
  exact ⟨f,lex,⟨round,gr⟩,exactG,fun n => repaired_principal_readings_agree f _ round n⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124
