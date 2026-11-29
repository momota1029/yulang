import Yulang.GeneralDeclarativeI65I74G06ProjectedMeaning498
import Yulang.GeneralDeclarativeI65I74OriginalWherePacket496

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach)
open GeneralDeclarativeOrigins321 (Supported restriction)
open GeneralDeclarativeLowerKnown321 (Knows)
open OpenTail414 (checkProjectedConstructor496 attachment_membership_guard_is_exact496)

abbrev G06ReadCorrelation498 (p : FullProblem) := G06OriginalSite498 p → List Nat → Bool

def G06CorrelationInputExact498 {p : FullProblem} (allowed : G06FrameAuthority498 p)
    (read : G06ReadCorrelation498 p) : Prop :=
  (∀ a token, allowed a → read a token = true → G06CorrelatedRead498 a) ∧
  ∀ a, allowed a → G06CorrelatedRead498 a → ∃ token, read a token = true

def checkG06NamedAvailability498 (p : FullProblem) (t : Table) (frame : G06ReadFrame498 p)
    (correlation : G06ReadCorrelation498 p) (key : G06SiteKey498) (ready : Bool)
    (w : G06FiniteWitness498) : Bool :=
  match frame w.original with
  | none => false
  | some a => decide (a.key = key) && (correlation a w.localData &&
      decide (checkProjectedConstructor496 p.old.state.core.current.ordinary t a.argument.lower = ready))

def checkG06LocalWire498 (p : FullProblem) (t : Table) (frame : G06ReadFrame498 p)
    (conflict : G06ReadConflict498) (correlation : G06ReadCorrelation498 p)
    (r : G06Report498) (w : G06FiniteWitness498) : Bool :=
  if checkG06ActualRawRoot498 p then decide (r = .rawRoot)
  else if (attach p.old.state.core.current.ordinary t).isSome then
    match r with
    | .rawRoot => false
    | .positiveMismatch key => conflict key w.localData
    | .delayed key => checkG06NamedAvailability498 p t frame correlation key false w
    | .ready key => checkG06NamedAvailability498 p t frame correlation key true w
  else false

theorem g06_named_availability_exact_given_a_correlated_body_reader498
    {p : FullProblem} {t : Table} {completed : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary completed} (exact : G06SupportExact498 source t)
    {frame : G06ReadFrame498 p} {allow : G06FrameAuthority498 p}
    (sourceFrame : G06FrameInputExact498 frame allow)
    {correlation : G06ReadCorrelation498 p} (correlated : G06CorrelationInputExact498 allow correlation)
    (key : G06SiteKey498) (ready : Bool) :
    (∃ w, checkG06NamedAvailability498 p t frame correlation key ready w = true) ↔
      ∃ a : G06OriginalSite498 p, allow a ∧ a.key = key ∧ G06CorrelatedRead498 a ∧
        if ready then ∃ tag, Knows (restriction source) a.argument.lower tag
        else ∀ tag, ¬ Knows (restriction source) a.argument.lower tag := by
  have support (a : G06OriginalSite498 p) :
      checkProjectedConstructor496 p.old.state.core.current.ordinary t a.argument.lower = ready ↔
        if ready then ∃ tag, Knows (restriction source) a.argument.lower tag
        else ∀ tag, ¬ Knows (restriction source) a.argument.lower tag := by
    cases ready
    · exact g06_negative_lower_test_is_exact_for_independent_support498 exact _
    · exact g06_positive_lower_test_is_exact_for_independent_support498 exact _
  constructor
  · rintro ⟨w,h⟩
    cases invoked : frame w.original with
    | none => simp [checkG06NamedAvailability498,invoked] at h
    | some a =>
      simp only [checkG06NamedAvailability498,invoked,Bool.and_eq_true,decide_eq_true_eq] at h
      have authority := (sourceFrame a).mpr ⟨w.original,invoked⟩
      exact ⟨a,authority,h.1,correlated.1 a _ authority h.2.1,(support a).mp h.2.2⟩
  · rintro ⟨a,allowed,actual,read,isReady⟩
    obtain ⟨token,invoked⟩ := (sourceFrame a).mp allowed
    obtain ⟨details,verified⟩ := correlated.2 a allowed read
    refine ⟨⟨token,details⟩,?_⟩
    simp only [checkG06NamedAvailability498,invoked,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨actual,verified,(support a).mpr isReady⟩

theorem g06_partial_direct_wire_exact_with_independent_correlated_reader498
    {p : FullProblem} {t : Table} {completed : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary completed} (exact : G06SupportExact498 source t)
    {frame : G06ReadFrame498 p} {allow : G06FrameAuthority498 p}
    (sourceFrame : G06FrameInputExact498 frame allow)
    {conflict : G06ReadConflict498} {known : G06ConflictKey498 → Prop}
    (sourceConflict : G06ConflictInputExact498 source conflict known)
    {correlation : G06ReadCorrelation498 p} (correlated : G06CorrelationInputExact498 allow correlation)
    (r : G06Report498) :
    (∃ w, checkG06LocalWire498 p t frame conflict correlation r w = true) ↔
      G06LocalMeaning498 source allow known r := by
  cases root : checkG06ActualRawRoot498 p
  · have notCycle : ¬ RootCycle p.old.state p.old.root := by
      rw [← g06_raw_root_test_does_not_need_a_support_table498,root]
      simp
    have physical := (attachment_membership_guard_is_exact496 ..).mpr exact.1
    cases r with
    | rawRoot => simp [checkG06LocalWire498,G06LocalMeaning498,root,notCycle,physical]
    | positiveMismatch key =>
      have exactKnown : (∃ w : G06FiniteWitness498, conflict key w.localData = true) ↔ known key := by
        constructor
        · rintro ⟨w,yes⟩
          exact (sourceConflict.1 key).mpr ⟨w.localData,yes⟩
        · intro h
          obtain ⟨data,yes⟩ := (sourceConflict.1 key).mp h
          exact ⟨⟨[],data⟩,yes⟩
      simpa [checkG06LocalWire498,root,G06LocalMeaning498,notCycle,physical] using exactKnown
    | delayed key =>
      simpa [checkG06LocalWire498,G06LocalMeaning498,root,notCycle,physical] using
        g06_named_availability_exact_given_a_correlated_body_reader498 exact sourceFrame correlated key false
    | ready key =>
      simpa [checkG06LocalWire498,G06LocalMeaning498,root,notCycle,physical] using
        g06_named_availability_exact_given_a_correlated_body_reader498 exact sourceFrame correlated key true
  · have actual := (g06_raw_root_test_does_not_need_a_support_table498 p).mp root
    cases r with
    | rawRoot =>
      constructor
      · intro _
        exact actual
      · intro _
        exact ⟨⟨[],[]⟩,by simp [checkG06LocalWire498,root]⟩
    | positiveMismatch _ | delayed _ | ready _ =>
      simp [checkG06LocalWire498,root,G06LocalMeaning498,actual]

theorem actual_raw_k2_overrides_local_wires_before_any_external_reader498
    (p : FullProblem) (t : Table) (frame : G06ReadFrame498 p) (conflict : G06ReadConflict498)
    (correlation : G06ReadCorrelation498 p) (actual : RootCycle p.old.state p.old.root) :
    (∀ w, checkG06LocalWire498 p t frame conflict correlation .rawRoot w = true) ∧
    (∀ r w, r ≠ .rawRoot → checkG06LocalWire498 p t frame conflict correlation r w = false) := by
  have detected := (g06_raw_root_test_does_not_need_a_support_table498 p).mpr actual
  refine ⟨fun w => by simp [checkG06LocalWire498,detected],fun r w other => ?_⟩
  cases r
  · contradiction
  all_goals simp [checkG06LocalWire498,detected]

theorem a_malformed_g06_local_table_does_not_certify_a_local_outcome498
    (p : FullProblem) (t : Table) (frame : G06ReadFrame498 p) (conflict : G06ReadConflict498)
    (correlation : G06ReadCorrelation498 p) (safe : ¬RootCycle p.old.state p.old.root)
    (bad : ¬ Nonempty (Attached p.old.state.core.current.ordinary t))
    (r : G06Report498) (w : G06FiniteWitness498) :
    checkG06LocalWire498 p t frame conflict correlation r w = false := by
  have rawFalse : checkG06ActualRawRoot498 p = false := by
    exact Bool.eq_false_iff.mpr (fun yes => safe ((g06_raw_root_test_does_not_need_a_support_table498 p).mp yes))
  have noAttach : (attach p.old.state.core.current.ordinary t).isSome = false := by
    exact Bool.eq_false_iff.mpr (fun yes => bad ((attachment_membership_guard_is_exact496 ..).mp yes))
  simp [checkG06LocalWire498,rawFalse,noAttach]

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
