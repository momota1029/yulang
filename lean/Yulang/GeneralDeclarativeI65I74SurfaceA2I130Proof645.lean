import Yulang.GeneralDeclarativeI65I74SurfaceA2I130Bridge645

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

private theorem upper_distinct_replay645 {bytes : ByteArray} {q : Nat} {d : UpperDoc}
    {f : Source2} {w : UpperWire} {o : OriginalReleaseRead645}
    (parse : readUpperDoc bytes = some d) (pre : preflightUpper645 d q = some w)
    (sep : ¬ FirstTierCollisionWritten645 d)
    (can : decodeTrial d.preludeOnlyText.toUTF8 = some f)
    (orig : readOriginalRelease645 bytes d f w = some o) :
    runKnown645 bytes q = some (.upper (tellUpper d q),.upper (publicUpper645 w o) o) := by
  have b : firstTierCollision645 d = false := by
    cases h : firstTierCollision645 d
    · rfl
    · exact False.elim (sep ((first_tier_collision_written645 d).mp h))
  simp only [runKnown645,parse,pre,b,Bool.false_eq_true,ite_false,Option.bind_eq_bind,Option.bind_some,can,orig]

private theorem upper_variants_outcome645 {bytes : ByteArray} {q : Nat} {d : UpperDoc}
    {f : Source2} {p : ProjectionAt} {x : RawProducer} {w : UpperWire}
    (parse : readUpperDoc bytes = some d) (pre : preflightUpper645 d q = some w)
    (src : SourceWritten645 bytes q (.first d f p x))
    (core : MethodAnswerWritten643 bytes q (.first d f p x) (.first (tellUpper d q)) (.first w)) :
    ∃ r ww, runKnown645 bytes q = some (r,ww) ∧ AnswerWritten645 bytes q (.first d f p x) r ww := by
  obtain ⟨same,lex,mem,_,can,raw⟩ := src.1
  by_cases collide : FirstTierCollisionWritten645 d
  · cases hd : d.form with
    | field t => simp [FirstTierCollisionWritten645,hd] at collide
    | companion c v =>
      exact ⟨.upperAmbiguous q (nominalFieldSite645 c) d.memberSite,.noConsumerWire,
        collision_no_consumer_wire645 parse hd collide pre,
        collision_report_written645 same hd mem collide⟩
  · have dec := decoded_authored_prelude645 can raw.decls
    obtain ⟨z,o,forget,source,rel,read,new,orig,use⟩ :=
      original_release_written645 same lex can raw core.2.1
    exact ⟨.upper (tellUpper d q),.upper (publicUpper645 w o) o,
      upper_distinct_replay645 parse pre collide dec new,
      ⟨collide,w,z,core,forget,source,rel,read,orig,use,rfl⟩⟩

theorem scoped_original_forward645 (bytes : ByteArray) (q : Nat) (src : MethodSource643)
    (h : SourceWritten645 bytes q src) :
    ∃ r w, AnswerWritten645 bytes q src r w ∧ checkKnown645 bytes q r w = true := by
  cases src with
  | first d f p x =>
    obtain ⟨w,parse,pre,core⟩ := upper_written_preflight645 h
    obtain ⟨r,ww,run,ans⟩ := upper_variants_outcome645 parse pre h core
    exact ⟨r,ww,ans,by simp [checkKnown645,run]⟩
  | second f p x l r => exact role_forward645 bytes q f p x l r h

theorem scoped_original_reverse645 (bytes : ByteArray) (q : Nat)
    (r : MethodReport645) (w : MethodWire645) (accepted : checkKnown645 bytes q r w = true) :
    ∃ src, SourceWritten645 bytes q src ∧ AnswerWritten645 bytes q src r w := by
  have run := of_decide_eq_true accepted
  cases parse : readUpperDoc bytes with
  | some d =>
    have b : runKnown645 bytes q = some (r,w) := run
    simp only [runKnown645,parse,Option.bind_eq_bind] at b
    obtain ⟨core,pre,_⟩ := Option.bind_eq_some_iff.mp b
    obtain ⟨f,p,x,src,old⟩ := upper_preflight_written645 parse pre
    obtain ⟨r',w',exactRun,answer⟩ := upper_variants_outcome645 parse pre src old
    have eq : (r',w') = (r,w) := Option.some.inj (exactRun.symm.trans run)
    have both := Prod.mk.inj eq
    exact ⟨.first d f p x,src,both.1 ▸ both.2 ▸ answer⟩
  | none =>
    have b : runKnown645 bytes q = some (r,w) := run
    simp only [runKnown645,parse,Option.bind_eq_bind] at b
    obtain ⟨⟨oldR,oldW⟩,_,result⟩ := Option.bind_eq_some_iff.mp b
    cases oldR with
    | first x => cases oldW <;> contradiction
    | second c =>
      cases oldW with
      | first x => contradiction
      | second v =>
        have both : MethodReport645.role c = r ∧ MethodWire645.role v = w :=
          Prod.mk.inj (Option.some.inj result)
        obtain ⟨rfl,rfl⟩ := both
        exact role_reverse645 bytes q c v parse accepted

theorem scoped_known_original_holds645 : ScopedKnownOriginalI130645 := by
  intro bytes q
  exact ⟨scoped_original_forward645 bytes q,scoped_original_reverse645 bytes q⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
