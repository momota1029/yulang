import Yulang.GeneralDeclarativeI65I74SurfaceA2I124Complete631
import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Negative629

set_option maxRecDepth 20000
set_option maxHeartbeats 24000000
set_option linter.unusedSimpArgs false

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.TestFiles631

def safe : Impl629 :=
  ⟨"Label",.listVar "b",[],[("out",.ordinary (.named "rose"))],some ("label",.string "安全")⟩

def original (first : Bool) : Source :=
  let f := Fixtures.file false
  if first then {f with decls := f.decls.take 12 ++ [.impl safe] ++ f.decls.drop 12}
  else {f with decls := f.decls ++ [.impl safe]}

def projection (first : Bool) : ProjectionAt :=
  ⟨if first then 13 else 12,0,"out","a","out"⟩

def onDisk (first : Bool) : ByteArray :=
  if first then (include_str "../../notes/design/i124-c631/fixtures/label-plain-first.yu").toUTF8
  else (include_str "../../notes/design/i124-c631/fixtures/label-plain-last.yu").toUTF8

theorem label_control_literal_canonical (first : Bool) :
    Canonical (onDisk first) 16 (original first) := by
  cases first <;> refine ⟨?_,rfl,by decide,by decide,by decide,by decide⟩ <;> congr 1

private theorem reject_premises_from_separate_stages
    {f : Source} {p : ProjectionAt} (pw : projectionAt f = some p)
    (ground : (produce f p).map GroundRelease.projection = some none)
    (readOK : ((produce f p).bind (read f)).isSome = true)
    (rec : I121.WrittenRecUse (recView f))
    (metas : ((hits f).mapM (inspectMetadata f p (exactGraph f 1))).isSome = true)
    (reached : (early f (exactGraph f 1) ⟨0,0⟩).returns ≠ []) :
    ∃ x,RawOriginal f p x ∧ ∃ j,Reaches f p j := by
  cases hb : produce f p with
  | none => simp [hb] at ground
  | some b =>
    have bn : b.projection = none := by simpa [hb] using ground
    obtain ⟨z,hz,ex⟩ := actual_producer_has_origin hb
    have ann : f.recursion.annotation = z.outputName := by
      by_cases hn : f.recursion.annotation = z.outputName
      · exact hn
      · simp [hb,read_shape hz ex,hn] at readOK
    have mm : ∃ ms,(hits f).mapM (inspectMetadata f p (exactGraph f 1)) = some ms := by
      cases hm : (hits f).mapM (inspectMetadata f p (exactGraph f 1)) with
      | none => simp [hm] at metas
      | some vs => exact ⟨vs,rfl⟩
    have cover := (metadataMap_iff_cover 1).mp mm
    have yes := (early_return_exists_iff 1 ⟨0,0⟩ cover).mp reached
    exact ⟨forgetProducer z,⟨(projection_lookup_iff f p).mp pw,
      legacyProducer_recovers_raw hz,rec,ann,cover,
      Or.inl ⟨(projection_absent_iff hz ex).mp bn,yes⟩⟩,yes⟩

/-- Both orders of the actual same-role ordinary associated-output control
satisfy all raw premises together. No accepted full replay is a premise here. -/
theorem label_control_has_all_raw_premises (first : Bool) :
    ∃ x,RawOriginal (original first) (projection first) x ∧
      ∃ j,Reaches (original first) (projection first) j := by
  apply reject_premises_from_separate_stages
  · cases first <;> decide
  · cases first <;> decide
  · cases first <;> decide
  · apply (show I121.checkRecUse (recView (original first)) = true ↔
        I121.WrittenRecUse (recView (original first)) by simp [I121.checkRecUse]).mp
    cases first <;> decide
  · cases first <;> decide
  · cases first <;> decide

/-- Apply the fixed repaired theorem, not a separately asserted result,
to each original disk fixture and recover the K2 report, independently
of declaration order. -/
theorem label_both_orders_apply_fixed_theorem (first : Bool) :
    ∃ c w, check (onDisk first) 16 c w = true ∧ c.outcome = .rejectedK2 := by
  obtain ⟨x,h,yes⟩ := label_control_has_all_raw_premises first
  obtain ⟨c,w,rep,ok⟩ := (scoped_canonical_raw_early_k2_repair_holds631 (onDisk first) 16).1
    (original first) (label_control_literal_canonical first) (projection first) x h
  have good := rep.2.2.2
  have oe : c.outcome = .rejectedK2 := by
    obtain ⟨j,hj⟩ := yes
    cases e : c.outcome with
    | rejectedK2 => rfl
    | kept k => rw [e] at good; exact False.elim (good.1 _ hj)
    | ambiguous => rw [e] at good; exact False.elim (good.1 _ hj)
  exact ⟨c,w,ok,oe⟩

private theorem rejects_raw {bytes : ByteArray} {f : Source} {q : Nat}
    (can : Canonical bytes q f) (no : I124.run f q = none) :
    (∀ c w,check bytes q c w = false) ∧ (∀ p x, ¬ RawOriginal f p x) := by
  constructor
  · intros
    simp [check,canonical_bytes_decode can,no]
  · intro p x raw
    obtain ⟨c,w,_,rr⟩ := rawOriginal_runs raw
    rw [← can.2.1,no] at rr
    contradiction

/-- The undeclared projected member control stays canonical but has
neither a raw authored witness nor an accepted claimed pair. -/
theorem undeclared_member_rejected631 :
    (∀ c w,check Fixtures.undeclaredMember.toUTF8 15 c w = false) ∧
    (∀ p x, ¬ RawOriginal Fixtures.missingFile p x) :=
  rejects_raw Fixtures.missing_member_bytes_canonical (by decide)

/-- The incompatible explicit procedure body is not rescued by its role default. -/
theorem wrong_explicit_body_rejected631 :
    (∀ c w,check Fixtures.wrongExplicitBody.toUTF8 15 c w = false) ∧
    (∀ p x, ¬ RawOriginal Fixtures.wrongBodyFile p x) :=
  rejects_raw Fixtures.wrong_body_bytes_canonical (by decide)

/-- An implementation with the wrong named type output does not have a raw
witness or a valid wire even though the original bytes are canonical. -/
theorem wrong_explicit_type_rejected631 :
    (∀ c w,check Fixtures.wrongImplType.toUTF8 15 c w = false) ∧
    (∀ p x, ¬ RawOriginal Fixtures.wrongTypeFile p x) :=
  rejects_raw Fixtures.wrong_type_bytes_canonical (by decide)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.TestFiles631
