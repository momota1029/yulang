import Yulang.GeneralDeclarativeI65I74SurfaceA2I124StageTwoRepairProof633
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124WhereProjectionGap632

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.MemberGap632

set_option maxRecDepth 9000
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false

private theorem exhaustive633 {dup named : Bool} {j : Nat} {r : Row2}
    (h : (authored dup named).rows[j]? = some r) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
    j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by
  have bound := (List.getElem?_eq_some_iff.mp h).choose
  change j < 14 at bound
  omega

private theorem only_impl633 {d n : Bool} {i : Nat} {v : Impl2}
    (h : (authored d n).rows[i]? = some (.impl v)) : i = 13 ∧ v = visitImpl n := by
  rcases exhaustive633 h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [authored,Fixtures.file] at h ⊢ <;> exact h.symm

private theorem only_role633 {d n : Bool} {i : Nat} {v : Role2}
    (h : (authored d n).rows[i]? = some (.role v)) :
    (i = 11 ∧ v = probeRole d) ∨ (i = 12 ∧ v = visitRole) := by
  rcases exhaustive633 h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [authored,Fixtures.file] at h ⊢ <;> simp [h]

private theorem old_impl_names633 {d n : Bool} {i : Nat} {v : Impl629}
    (h : (authored d n).rows[i]? = some (.legacy (.impl v))) :
    v.role ≠ "Probe" ∧ v.role ≠ "Visit" := by
  rcases exhaustive633 h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [authored,Fixtures.file] at h <;>
    simp [← h,Fixtures.stone,Fixtures.leftImpl,Fixtures.rightImpl,Fixtures.pairImpl]

theorem duplicate_control_bytes_canonical633 (d n : Bool) :
    CanonicalMulti (authored d n).emit.toUTF8 (authored d n).consumerRow (authored d n) := by
  refine ⟨rfl,rfl,by cases d <;> cases n <;> decide,by cases d <;> cases n <;> decide,by cases d <;> cases n <;> decide,by cases d <;> cases n <;> decide,?_⟩
  constructor
  · intro j i h
    obtain ⟨_,rfl⟩ := only_impl633 h
    exact ⟨12,visitRole,rfl,rfl⟩
  · intro j i h k r hr
    have name := old_impl_names633 h
    rcases only_role633 hr with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact fun e => name.1 e.symm
    · exact fun e => name.2 e.symm

theorem duplicate_control_reader_readiness633 (d n : Bool) :
    ∀ row ∈ (authored d n).rows, TrialRowReady632 row := by
  intro row seen
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp seen
  have ix := List.getElem?_eq_some_iff.mpr ⟨hi,e⟩
  cases row with
  | legacy d => trivial
  | role r => trivial
  | impl i =>
    obtain ⟨_,rfl⟩ := only_impl633 ix
    refine ⟨by simp [visitImpl],?_⟩
    intro w h
    have ww : w = child n := by simpa [visitImpl] using h
    subst w
    simp [child]

theorem duplicate_control_decodes_with_trial633 (d n : Bool) :
    decodeTrial (authored d n).emit.toUTF8 = some (authored d n) :=
  decode_trial_canonical_exact632 (duplicate_control_bytes_canonical633 d n)
    (duplicate_control_reader_readiness633 d n)

/-- No alternate canonical source with a full raw witness can spell the
duplicate-member witness bytes, whether the named equality is explicit
or omitted. This is a source-only obstruction, independent of the
new checker. The old executable that motivated it is preserved. -/
theorem duplicate_bytes_have_no_canonical_raw_witness633 (named : Bool)
    (q : Nat) (f : Source2) (p : ProjectionAt) (x : RawProducer) (l r : Shape)
    (can : CanonicalMulti (authored true named).emit.toUTF8 q f) :
    ¬ RawMulti f p x l r := by
  intro raw
  have e := Option.some.inj ((decode_trial_exact_for_raw632 can raw).symm.trans
    (duplicate_control_decodes_with_trial633 true named))
  subst f
  cases named
  · exact duplicate_projected_decoded_source_has_no_raw_witness632 p x l r raw
  · exact duplicate_named_decoded_source_has_no_raw_witness632 p x l r raw

/-- Both exact duplicate-member authored forms (two declarations for the
same projected label, with or without an explicit named where equation)
reject every claimed repaired report and wire. This does not choose which
diagnostic a general compiler should display for the malformed declaration. -/
theorem repaired_checker_rejects_duplicate_control633 (named : Bool) (q : Nat)
    (c : NewReport) (w : MultiWire) :
    checkMultiStageTwoRepairI124 (authored true named).emit.toUTF8 q c w = false := by
  cases h : checkMultiStageTwoRepairI124 (authored true named).emit.toUTF8 q c w with
  | false => rfl
  | true =>
    obtain ⟨f,p,x,l,r,can,raw,_,_⟩ := repaired_stage_two_reverse633 _ _ _ _ h
    exact False.elim (duplicate_bytes_have_no_canonical_raw_witness633 named q f p x l r can raw)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.MemberGap632
