import Yulang.GeneralDeclarativeI65I74SurfaceA2I125UpperAuthored643

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

def GroundLanesWritten (f : Source2) : Prop :=
  f.consumer.method ≠ f.producer.method ∧
  (∀ (j : Nat) (r : Role629), f.rows[j]? = some (.legacy (.role r)) → r.method ≠ f.consumer.method) ∧
  (∀ (j : Nat) (r : Role2), f.rows[j]? = some (.role r) → r.declaration.method ≠ f.producer.method)

def LegacyReleaseOwners (f : Source2) (p : ProjectionAt) (z : ProducerOrigin) : Prop :=
  p.owner = z.root ∧ z.root < UpperDoc.legacyLength f ∧
  z.left.row < UpperDoc.legacyLength f ∧ z.right.row < UpperDoc.legacyLength f

/-- Independent prelude conditions for either upper member shape. The
producer is the inherited authored witness, not a consumer winning
candidate. No successful release, return path, role match or wire
supplied by the caller is among these conditions. -/
structure UpperCoreWritten (d : UpperDoc) (f : Source2) (p : ProjectionAt)
    (x : RawProducer) : Prop where
  nominal : ConstructorWritten d f
  lanes : GroundLanesWritten f
  decls : WrittenDecls635 f
  recUse : I121.WrittenRecUse (recView f.shadow)
  projection : ProjectionWritten f.shadow p
  producer : RawProducerWritten f.shadow p x
  annotation : f.recursion.annotation = x.outputName
  useExists : ∃ u, UpperUseWritten d f u
  -- This concerns where the producer's actual declaration was written,
  -- not a demand made by the consumer (which has no role goal).
  prefixOwners : p.owner = x.root ∧ x.root < UpperDoc.legacyLength f ∧
    x.left.row < UpperDoc.legacyLength f ∧ x.right.row < UpperDoc.legacyLength f

def ExactUpperRetained (bytes : ByteArray) (d : UpperDoc) (f : Source2)
    (p : ProjectionAt) (x : RawProducer) (w : UpperWire) : Prop :=
  UpperMemberWire bytes d w ∧ UpperUseWritten d f w.originalUse ∧
  w.shiftedPrelude = d.preludeShift ∧
  w.graph.fieldSite = d.relocatePrelude f.fieldSite ∧
  w.graph.recCallSite = d.relocatePrelude f.recCallSite ∧
  ∃ z, forgetProducer z = x ∧ ProducerWritten f.shadow p z ∧
    ExactRelease f.shadow z w.release ∧ ExactRead f.shadow z w.rawRead ∧
    ExactFreshGraph f.shadow {w.graph with
      fieldSite := fieldSite f.shadow
      recCallSite := recCallSite f.shadow}

/-- The proof derives that the actual consumer byte anchor is separate from
the prelude read's local anchor. Neither one stands for the other. -/
theorem upper_core_runs (d : UpperDoc) (f : Source2) (p : ProjectionAt)
    (x : RawProducer) (mem : WrittenUpperMember d) (raw : UpperCoreWritten d f p x)
    (decoded : decodeTrial d.preludeOnlyText.toUTF8 = some f) :
    ∃ w, runUpperFor d (f.consumerRow + d.form.rowShift) =
      some (tellUpper d (f.consumerRow + d.form.rowShift),w) ∧
      ExactUpperRetained d.emit.toUTF8 d f p x w := by
  obtain ⟨z,forgot,wr⟩ := rawProducer_constructs_legacy raw.producer
  obtain ⟨b,ran,ex⟩ := authored_producer_replays wr
  have ann : f.shadow.recursion.annotation = z.outputName := by
    change f.recursion.annotation = z.outputName
    exact raw.annotation.trans (congrArg RawProducer.outputName forgot).symm
  have readOK : read f.shadow b = some (expectedRead f.shadow z) := by
    simp [read_shape wr ex,ann]
  have readExact : ExactRead f.shadow z (expectedRead f.shadow z) := by
    simp [ExactRead,expectedRead]
  let g := exactGraph f.shadow 1
  obtain ⟨other,gr,eg⟩ := composed_fresh_graph_exact f.shadow (expectedRead f.shadow z) rfl
  have gRun : fresh f.shadow (expectedRead f.shadow z) = some g := by
    simp [g,fresh_graph_def,expectedRead]
  have eg' : ExactFreshGraph f.shadow g := by
    have eq : other = g := Option.some.inj (gr.symm.trans gRun)
    simpa [eq] using eg
  obtain ⟨u,wu⟩ := raw.useExists
  let g' : I121.FreshGraph := {g with
    fieldSite := d.relocatePrelude f.fieldSite
    recCallSite := d.relocatePrelude f.recCallSite}
  let w : UpperWire := ⟨b,expectedRead f.shadow z,g',d.preludeShift,d.memberSite,d.receiverSite,
    u,d.argumentSite,d.requestSite⟩
  refine ⟨w,?_,?_⟩
  · have pRan := (projection_lookup_iff f.shadow p).mpr raw.projection
    have legacy := raw.prefixOwners
    have mem' := (own_member_exact d).mpr mem
    have nom := (constructor_written_exact d f).mpr raw.nominal
    have dec := (static_declarations_written f).mpr raw.decls
    have sep := (ground_method_separation_exact633 f).mpr raw.lanes
    have recOK : I121.checkRecUse (recView f.shadow) = true := by
      simpa [I121.checkRecUse] using raw.recUse
    have useRan := (argument_use_is_written d f u).mpr wu
    have rwRoot : b.base.root = x.root := ex.1.trans (congrArg RawProducer.root forgot)
    have rwLeft : b.base.left = x.left.row := ex.2.1.trans (congrArg (fun z : RawProducer => z.left.row) forgot)
    have rwRight : b.base.right = x.right.row := ex.2.2.1.trans (congrArg (fun z : RawProducer => z.right.row) forgot)
    simp only [runUpperFor,mem',Bool.not_true,Bool.false_eq_true,ite_false,decoded,
      Option.bind_eq_bind,Option.bind_some,nom,dec,sep,bne_self_eq_false,Bool.or_self,
      useRan,recOK,pRan,ran,readOK,gRun]
    simp [rwRoot,rwLeft,rwRight,legacy.1,legacy.2.1,legacy.2.2.1,legacy.2.2.2,w,g']
  · refine ⟨⟨rfl,rfl,rfl,rfl,upper_byte_origin rfl mem⟩,wu,rfl,rfl,rfl,z,forgot,wr,ex,readExact,?_⟩
    have fSite := eg'.1
    have rSite := eg'.2.1
    simpa [w,g',← fSite,← rSite] using eg'

theorem upper_core_recovers {bytes : ByteArray} {d : UpperDoc} {q : Nat}
    {c : UpperReport} {w : UpperWire}
    (original : readUpperDoc bytes = some d)
    (ran : runUpperFor d q = some (c,w)) :
    ∃ f p x, q = f.consumerRow + d.form.rowShift ∧
      CanonicalMulti d.preludeOnlyText.toUTF8 f.consumerRow f ∧
      UpperCoreWritten d f p x ∧ c = tellUpper d q ∧ ExactUpperRetained bytes d f p x w := by
  have eqOriginal := read_upper_accepts_whole_bytes original
  unfold runUpperFor at ran
  by_cases own : ownUpperMember d = true
  · have written := (own_member_exact d).mp own
    simp only [own,Bool.not_true,Bool.false_eq_true,ite_false] at ran
    obtain ⟨f,decoded,ran⟩ := Option.bind_eq_some_iff.mp ran
    split at ran
    · contradiction
    rename_i noGuardFail
    have guards : q = f.consumerRow + d.form.rowShift ∧ validGroundSeparation f = true ∧
      nominalConstructionOK d f = true ∧ checkStaticDecls f = true := by
      simpa [Bool.or_eq_true,not_or,bne_iff_ne,ne_eq,and_assoc] using noGuardFail
    obtain ⟨u,hu,ran⟩ := Option.bind_eq_some_iff.mp ran
    split at ran
    · contradiction
    rename_i recBool
    have rr : I121.WrittenRecUse (recView f.shadow) := by
      simpa [I121.checkRecUse] using recBool
    obtain ⟨p,pp,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨b,bp,ran⟩ := Option.bind_eq_some_iff.mp ran
    split at ran
    · contradiction
    rename_i noPrefixFail
    have legacy : p.owner = b.base.root ∧ b.base.root < UpperDoc.legacyLength f ∧
        b.base.left < UpperDoc.legacyLength f ∧ b.base.right < UpperDoc.legacyLength f := by
      simpa [Bool.or_eq_true,not_or,bne_iff_ne,ne_eq,and_assoc] using noPrefixFail
    obtain ⟨a,ar,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨g,gr,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨cE,wE⟩ := Prod.mk.inj (Option.some.inj ran)
    subst c w
    obtain ⟨z,zRaw,zExact⟩ := actual_producer_has_origin bp
    have ann : f.shadow.recursion.annotation = z.outputName := by
      by_cases dec : f.shadow.recursion.annotation = z.outputName
      · exact dec
      · simp [read_shape zRaw zExact,dec] at ar
    have rd : a = expectedRead f.shadow z := by
      have h := ar
      rw [read_shape zRaw zExact,show (if f.shadow.recursion.annotation = z.outputName
        then some (expectedRead f.shadow z) else none) = some (expectedRead f.shadow z) from by simp [ann]] at h
      exact (Option.some.inj h).symm
    have readExact : ExactRead f.shadow z a := by simp [rd,ExactRead,expectedRead]
    have graphExact : ExactFreshGraph f.shadow g := by
      obtain ⟨gg,ggReplayed,hgg⟩ :=
        composed_fresh_graph_exact f.shadow a (by simp [rd,expectedRead])
      have geq : gg = g := Option.some.inj (ggReplayed.symm.trans gr)
      simpa [geq] using hgg
    have use := (argument_use_is_written d f u).mp hu
    refine ⟨f,p,forgetProducer z,guards.1,decoded_trial_source_is_canonical633 decoded,
      ⟨(constructor_written_exact d f).mp guards.2.2.1,
        (ground_method_separation_exact633 f).mp guards.2.1,
        (static_declarations_written f).mp guards.2.2.2,rr,
        (projection_lookup_iff f.shadow p).mp pp,legacyProducer_recovers_raw zRaw,ann,
        ⟨u,use⟩,?_ ⟩,rfl,?_⟩
    · change p.owner = z.root ∧ z.root < UpperDoc.legacyLength f ∧
        z.left.row < UpperDoc.legacyLength f ∧ z.right.row < UpperDoc.legacyLength f
      rw [← zExact.1,← zExact.2.1,← zExact.2.2.1]
      exact legacy
    · refine ⟨⟨rfl,rfl,rfl,rfl, upper_byte_origin eqOriginal written⟩,
        use,rfl,rfl,rfl,z,rfl,zRaw,zExact,readExact,?_⟩
      have fSite := graphExact.1
      have rSite := graphExact.2.1
      simpa [← fSite,← rSite] using graphExact
  · have e : ownUpperMember d = false := by cases h : ownUpperMember d <;> simp_all
    simp [e] at ran

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
