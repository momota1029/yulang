import Yulang.GeneralDeclarativeI65I74SurfaceA2I130Goal645

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

theorem nominal_field_bytes645 (d : UpperDoc) (c : CompanionLit) (v : NomLit)
    (h : d.form = .companion c v) :
    d.emit.toUTF8.extract (nominalFieldSite645 c).lo (nominalFieldSite645 c).hi =
      c.label.toUTF8 := by
  let front := "struct " ++ c.owner ++ " { "
  let back := ": " ++ c.inputEnum ++ " } with:" ++ "\n" ++
    c.methodPrefix ++ c.method ++ c.memberSuffix ++ "\n\n" ++ d.prelude ++
    "\n" ++ d.callLine ++ "\n"
  have he : d.emit = front ++ c.label ++ back := by
    simp [front, back, UpperDoc.emit, UpperDoc.callSitePrefix, UpperForm.extra,
      CompanionLit.emit, CompanionLit.header, h, String.append_assoc]
  have hz := splice_window front c.label back
  rw [he]
  exact hz

theorem collision_report_written645 {bytes : ByteArray} {q : Nat}
    {d : UpperDoc} {f : Source2} {p : ProjectionAt} {x : RawProducer}
    {c : CompanionLit} {v : NomLit}
    (same : bytes = d.emit.toUTF8) (form : d.form = .companion c v)
    (mem : WrittenUpperMember d) (collision : FirstTierCollisionWritten645 d) :
    AnswerWritten645 bytes q (.first d f p x)
      (.upperAmbiguous q (nominalFieldSite645 c) d.memberSite) .noConsumerWire := by
  have name : d.request = c.method := by
    simpa [WrittenUpperMember,form,UpperForm.lookupName] using mem.1
  have label : c.label = d.request := by simpa [FirstTierCollisionWritten645,form] using collision
  refine ⟨rfl,c,v,form,label,name.symm,rfl,rfl,?_,?_⟩
  · rw [same, nominal_field_bytes645 d c v form, label]
  · rw [same, declared_member_site_exact, form, UpperForm.lookupName, name]

/-- The ambiguity arm does not run the role branch or output any old wire.
The preflight only validates the existing producer-side envelope. -/
theorem collision_no_consumer_wire645 {bytes : ByteArray} {q : Nat}
    {d : UpperDoc} {c : CompanionLit} {v : NomLit} {core : UpperWire}
    (parse : readUpperDoc bytes = some d) (form : d.form = .companion c v)
    (collides : FirstTierCollisionWritten645 d) (pre : preflightUpper645 d q = some core) :
    runKnown645 bytes q = some
      (.upperAmbiguous q (nominalFieldSite645 c) d.memberSite,.noConsumerWire) := by
  simp [runKnown645,parse,form,(first_tier_collision_written645 d).mpr collides,pre]

theorem check_collision_excludes_legacy_winner645 {bytes : ByteArray} {q : Nat}
    {d : UpperDoc} {c : CompanionLit} {v : NomLit} {core : UpperWire}
    (parse : readUpperDoc bytes = some d) (form : d.form = .companion c v)
    (collides : FirstTierCollisionWritten645 d) (pre : preflightUpper645 d q = some core)
    (r : UpperReport) (w : UpperWire) (o : OriginalReleaseRead645) :
    checkKnown645 bytes q (.upper r) (.upper w o) = false := by
  simp [checkKnown645,collision_no_consumer_wire645 parse form collides pre]

theorem retained_token_window_verified645 {bytes : ByteArray} {d : UpperDoc} {f : Source2}
    {v : GroundChild} {o : WrittenLeaf645} (h : readOriginalLeaf645 bytes d f v = some o) :
    OriginalTokenBytes645 bytes o.ty ∧ OriginalTokenBytes645 bytes o.body := by
  unfold readOriginalLeaf645 at h
  obtain ⟨t,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i both
    have bo : tokenBytes645 bytes t = true ∧ tokenBytes645 bytes b = true :=
      by simpa only [Bool.and_eq_true] using both
    have e : WrittenLeaf645.mk t b = o := Option.some.inj h
    subst o
    exact ⟨(token_bytes_exact645 bytes t).mp bo.1,(token_bytes_exact645 bytes b).mp bo.2⟩
  · contradiction

theorem published_origins_are_rebuilt645 (w : UpperWire) (o : OriginalReleaseRead645) :
    (publicUpper645 w o).release.left.ty.origin.site = o.left.ty.site ∧
    (publicUpper645 w o).release.left.body.origin.site = o.left.body.site ∧
    (publicUpper645 w o).release.right.ty.origin.site = o.right.ty.site ∧
    (publicUpper645 w o).release.right.body.origin.site = o.right.body.site ∧
    (publicUpper645 w o).rawRead.grant.useSite = o.readUse := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem upper_scope_from_written_decls645 (d : UpperDoc) (f : Source2)
    (mem : WrittenUpperMember d) (same : f.consumer.method = d.request)
    (decls : WrittenDecls635 f) : UpperFileScope645 d f := by
  refine ⟨mem,?_⟩
  intro j v hv
  obtain ⟨ri,r,hm,_,_,_,_⟩ := decls j v hv
  obtain ⟨_,⟨hr,n,_⟩,name,two⟩ := hm
  rcases hr with row | ⟨one,_⟩
  · exact ⟨ri,r,row,n,two,name.trans same⟩
  · omega


theorem producer_preflight_unchanged645 (d : UpperDoc) (q : Nat) :
    (preflightUpper645 d q).map (fun w => (tellUpper d q,w)) = runUpperFor d q := by
  unfold preflightUpper645 runUpperFor
  cases ownUpperMember d <;> simp only [Bool.not_false,Bool.not_true,ite_true,
    Bool.false_eq_true,ite_false,Option.map_none]
  simp only [Option.bind_eq_bind,Option.map_bind,Function.comp_def]
  apply congrArg (Option.bind (decodeTrial d.preludeOnlyText.toUTF8))
  funext f
  split
  · simp only [Option.map_none]
  · simp only [Option.map_bind,Function.comp_def]
    apply congrArg (Option.bind (argumentUse d f))
    funext u
    split
    · simp only [Option.map_none]
    · simp only [Option.map_bind,Function.comp_def]
      apply congrArg (Option.bind (projectionAt f.shadow))
      funext p
      apply congrArg (Option.bind (produce f.shadow p))
      funext b
      split
      · simp only [Option.map_none]
      · simp only [Option.map_bind,Function.comp_def,Option.pure_def,Option.map_some]

theorem role_replay_identical645 (bytes : ByteArray) (q : Nat) (r : Report635) (w : Wire635)
    (absent : readUpperDoc bytes = none) :
    checkKnown645 bytes q (.role r) (.role w) = true ↔
      checkKnown643 bytes q (.second r) (.second w) = true := by
  cases h : runKnown643 bytes q with
  | none => simp [checkKnown645,checkKnown643,runKnown645,absent,h]
  | some cs =>
    obtain ⟨rep,wire⟩ := cs
    cases rep <;> cases wire <;>
      simp [checkKnown645,checkKnown643,runKnown645,absent,h]

theorem role_forward645 (bytes : ByteArray) (q : Nat) (f : Source2) (p : ProjectionAt)
    (x : RawProducer) (l r : Shape) (h : SourceWritten645 bytes q (.second f p x l r)) :
    ∃ c w, AnswerWritten645 bytes q (.second f p x l r) c w ∧ checkKnown645 bytes q c w = true := by
  obtain ⟨c,w,answer,ok⟩ := scoped_method_forward643 bytes q _ h.1
  cases c <;> cases w <;> try simp [MethodAnswerWritten643] at answer
  rename_i rep wire
  have absent := (accepted_role_replay_only_after_upper_absence ok).1
  exact ⟨.role rep,.role wire,answer,(role_replay_identical645 bytes q rep wire absent).mpr ok⟩

theorem role_reverse645 (bytes : ByteArray) (q : Nat) (r : Report635) (w : Wire635)
    (absent : readUpperDoc bytes = none)
    (ok : checkKnown645 bytes q (.role r) (.role w) = true) :
    ∃ src, SourceWritten645 bytes q src ∧ AnswerWritten645 bytes q src (.role r) (.role w) := by
  obtain ⟨src,hs,ha⟩ := scoped_method_reverse643 bytes q (.second r) (.second w)
    ((role_replay_identical645 bytes q r w absent).mp ok)
  cases src with
  | first d f p x => simp [MethodAnswerWritten643] at ha
  | second f p x l a => exact ⟨.second f p x l a,⟨hs,True.intro⟩,ha⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
