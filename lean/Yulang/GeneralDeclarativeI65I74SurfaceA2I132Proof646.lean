import Yulang.GeneralDeclarativeI65I74SurfaceA2I132Leaf646

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

set_option maxHeartbeats 1800000

theorem run635_producer646 {f : Source2} {q : Nat} {c : Report635} {v : Wire635}
    {p : ProjectionAt} (pp : projectionAt f.shadow = some p)
    (h : run635 f q = some (c,v)) :
    produce f.shadow p = some v.release := by
  unfold run635 at h
  split at h
  · contradiction
  · simp only [Option.bind_eq_bind] at h
    obtain ⟨use,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · contradiction
    · simp only [pp, Option.bind_some] at h
      obtain ⟨b,bp,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨a,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨g,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨xs,_,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · contradiction
      · obtain ⟨md,_,h⟩ := Option.bind_eq_some_iff.mp h
        have eq := (Prod.mk.inj (Option.some.inj h)).2
        simpa only [← eq] using bp

theorem public_role_physical646 (f : Source2) (l r : Shape)
    (v : Wire635) (a b : WrittenLeaf645) :
    RoleWireModelWritten643 f l r (publicRole646 v a b) ↔
    RoleWireModelWritten643 f l r v := Iff.rfl

theorem written_role_origins646 {bytes : ByteArray} {f : Source2} {q : Nat}
    {p : ProjectionAt} {x : RawProducer} {l r : Shape} {c : Report635} {v : Wire635}
    (can : CanonicalMulti bytes q f) (raw : RawAuthored635 f p x l r)
    (ran : run635 f q = some (c,v)) :
    ∃ (z : ProducerOrigin) (a b : WrittenLeaf645),
      forgetProducer z = x ∧ ProducerWritten f.shadow p z ∧ ExactRelease f.shadow z v.release ∧
      RoleOriginsWritten646 bytes f z a b ∧
      readRoleLeaf646 bytes f v.release.left = some a ∧
      readRoleLeaf646 bytes f v.release.right = some b := by
  have legacy := raw.2.1
  have pp := (projection_lookup_iff f.shadow p).mpr raw.1
  obtain ⟨z,forget,source⟩ := rawProducer_constructs_legacy legacy
  obtain ⟨released,replay,exactR⟩ := authored_producer_replays source
  have relEq := Option.some.inj (replay.symm.trans (run635_producer646 pp ran))
  have ex : ExactRelease f.shadow z v.release := relEq ▸ exactR
  have sourceCopy := source
  have exCopy := ex
  obtain ⟨_,_,_,_,_,leftExact,rightExact,_,_,_,_,_,_,_⟩ := ex
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,leftWritten,rightWritten,_,_,_⟩ := source
  have same := can.1
  subst bytes
  obtain ⟨a,ra,ta,ab⟩ := role_leaf_written646 can leftWritten leftExact
  obtain ⟨b,rb,bt,bb⟩ := role_leaf_written646 can rightWritten rightExact
  exact ⟨z,a,b,forget,sourceCopy,exCopy,⟨ta,ab,bt,bb⟩,ra,rb⟩

theorem lift_known_answer646 {bytes : ByteArray} {q : Nat} {src : MethodSource643}
    {r : MethodReport645} {w : MethodWire645}
    (hs : SourceWritten645 bytes q src) (ha : AnswerWritten645 bytes q src r w)
    (ok : checkKnown645 bytes q r w = true) :
    ∃ v, AnswerWritten646 bytes q src r v ∧ runKnown646 bytes q = some (r,v) := by
  have old : runKnown645 bytes q = some (r,w) := of_decide_eq_true ok
  cases w with
  | upper u o =>
    exact ⟨.upper u o,ha,by simp [runKnown646,old]⟩
  | noConsumerWire =>
    exact ⟨.noConsumerWire,ha,by simp [runKnown646,old]⟩
  | role v =>
    cases src <;> cases r <;> try contradiction
    rename_i f p x l rr c
    obtain ⟨can,no,raw⟩ := hs.1
    have absent := old_canonical_forms_are_not_upper can
    have oldOK := (role_replay_identical645 bytes q c v absent).mp ok
    obtain ⟨_,g,dec,_,ran⟩ := accepted_role_replay_only_after_upper_absence oldOK
    have decf := written_decoder635 can raw
    have id : g = f := Option.some.inj (dec.symm.trans decf)
    subst g
    obtain ⟨z,a,b,forget,wr,exactR,orig,ra,rb⟩ := written_role_origins646 can raw ran
    have phys := (public_role_physical646 f l rr v a b).mpr ha.2.1
    exact ⟨.role (publicRole646 v a b) a b,⟨v,z,ha,forget,wr,exactR,orig,rfl,phys⟩,
      by simp [runKnown646,old,decf,ra,rb]⟩

theorem scoped_role_forward646 (bytes : ByteArray) (q : Nat) (src : MethodSource643)
    (hs : SourceWritten645 bytes q src) :
    ∃ r w, AnswerWritten646 bytes q src r w ∧ checkKnown646 bytes q r w = true := by
  obtain ⟨r,old,ha,ok⟩ := scoped_original_forward645 bytes q src hs
  obtain ⟨w,hw,ran⟩ := lift_known_answer646 hs ha ok
  exact ⟨r,w,hw,by simp [checkKnown646,ran]⟩

theorem scoped_role_reverse646 (bytes : ByteArray) (q : Nat)
    (r : MethodReport645) (w : MethodWire646) (ok : checkKnown646 bytes q r w = true) :
    ∃ src, SourceWritten645 bytes q src ∧ AnswerWritten646 bytes q src r w := by
  have ran : runKnown646 bytes q = some (r,w) := of_decide_eq_true ok
  obtain ⟨⟨ro,wo⟩,hold,next⟩ := Option.bind_eq_some_iff.mp ran
  have ho : checkKnown645 bytes q ro wo = true := by simp [checkKnown645,hold]
  obtain ⟨src,hs,ha⟩ := scoped_original_reverse645 bytes q ro wo ho
  obtain ⟨v,hv,rv⟩ := lift_known_answer646 hs ha ho
  have eq := Prod.mk.inj (Option.some.inj (rv.symm.trans ran))
  exact ⟨src,hs,eq.1 ▸ eq.2 ▸ hv⟩

theorem scoped_known_original_role_holds646 : ScopedKnownOriginalRoleI132646 := by
  intro bytes q
  exact ⟨scoped_role_forward646 bytes q, scoped_role_reverse646 bytes q⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
