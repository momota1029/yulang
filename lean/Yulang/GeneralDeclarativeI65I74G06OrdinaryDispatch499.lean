import Yulang.GeneralDeclarativeI65I74G06HeadNat499

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeOrigins321 (Supported restriction)
open GeneralDeclarativeWitnessOrigins350 (Table attach)
open GeneralDeclarativeLowerKnown321 (Knows)
open OpenTail414 (checkProjectedConstructor496 attachment_membership_guard_is_exact496)

def G06OrdinaryCorrelation499 {p : FullProblem} (a : G06OriginalSite498 p) : Prop :=
  a.frame.names.input a.binder = a.frame.input a.binder ∧
    G06OriginalOrdinaryHeadSpan499 a ∧ G06OriginalWhereSpan499 a

def checkG06OrdinaryDispatchNat499 (p : FullProblem) (t : Table)
    (frame : G06ReadFrame498 p) (conflict : G06ReadConflict498) :
    Sum Flat481.FlatReport G06Report498 →
      Sum Flat481.FlatWitness G06FiniteWitness498 → Bool :=
  checkG06DispatchEnvelope499 p t frame conflict checkG06OrdinaryCorrelationNat499

private theorem originalNatAvailability499
    {p : FullProblem} {t : Table} {completed : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary completed} (exact : G06SupportExact498 source t)
    {frame : G06ReadFrame498 p} {allow : G06FrameAuthority498 p}
    (sourceFrame : G06FrameInputExact498 frame allow)
    (key : G06SiteKey498) (ready : Bool) :
    (∃ w, checkG06NamedAvailability498 p t frame checkG06OrdinaryCorrelationNat499 key ready w = true) ↔
      ∃ a : G06OriginalSite498 p, allow a ∧ a.key = key ∧ G06OrdinaryCorrelation499 a ∧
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
    cases invoke : frame w.original with
    | none => simp [checkG06NamedAvailability498,invoke] at h
    | some a =>
      simp only [checkG06NamedAvailability498,invoke,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨a,(sourceFrame a).mpr ⟨w.original,invoke⟩,h.1,
        (g06_nat_correlation_replays_the_real_where_clause_and_all_ordinary_heads499 a).mp ⟨w.localData,h.2.1⟩,
        (support a).mp h.2.2⟩
  · rintro ⟨a,authority,hasKey,correlated,available⟩
    obtain ⟨token,called⟩ := (sourceFrame a).mp authority
    obtain ⟨data,seen⟩ :=
      (g06_nat_correlation_replays_the_real_where_clause_and_all_ordinary_heads499 a).mpr correlated
    refine ⟨⟨token,data⟩,?_⟩
    simp only [checkG06NamedAvailability498,called,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨hasKey,seen,(support a).mpr available⟩

def G06OrdinaryLocalMeaning499 {p : FullProblem} {completed : Nat → Prop}
    (source : Supported p.old.state.core.current.ordinary completed)
    (allow : G06FrameAuthority498 p) (known : G06ConflictKey498 → Prop) : G06Report498 → Prop
  | .rawRoot => RootCycle p.old.state p.old.root
  | .positiveMismatch key => ¬ RootCycle p.old.state p.old.root ∧ known key
  | .delayed key => ¬ RootCycle p.old.state p.old.root ∧
      ∃ a : G06OriginalSite498 p, allow a ∧ a.key = key ∧ G06OrdinaryCorrelation499 a ∧
        ∀ tag, ¬ Knows (restriction source) a.argument.lower tag
  | .ready key => ¬ RootCycle p.old.state p.old.root ∧
      ∃ a : G06OriginalSite498 p, allow a ∧ a.key = key ∧ G06OrdinaryCorrelation499 a ∧
        ∃ tag, Knows (restriction source) a.argument.lower tag

theorem original_g06_ordinary_dispatch_exact_at_the_supplied_frame499
    {p : FullProblem} {t : Table} {completed : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary completed} (exact : G06SupportExact498 source t)
    {frame : G06ReadFrame498 p} {allow : G06FrameAuthority498 p}
    (sourceFrame : G06FrameInputExact498 frame allow)
    {conflict : G06ReadConflict498} {known : G06ConflictKey498 → Prop}
    (sourceConflict : G06ConflictInputExact498 source conflict known)
    (r : G06Report498) :
    (∃ w, checkG06OrdinaryDispatchNat499 p t frame conflict (.inr r) (.inr w) = true) ↔
      G06OrdinaryLocalMeaning499 source allow known r := by
  cases root : checkG06ActualRawRoot498 p
  · have noCycle : ¬ RootCycle p.old.state p.old.root := by
      rw [←g06_raw_root_test_does_not_need_a_support_table498,root]
      simp
    have physical := (attachment_membership_guard_is_exact496 ..).mpr exact.1
    cases r with
    | rawRoot => simp [checkG06OrdinaryDispatchNat499,checkG06DispatchEnvelope499,
        checkG06LocalWire498,G06OrdinaryLocalMeaning499,root,noCycle,physical]
    | positiveMismatch key =>
      have exactKnown : (∃ w : G06FiniteWitness498, conflict key w.localData = true) ↔ known key :=
        ⟨fun ⟨w,yes⟩ => (sourceConflict.1 key).mpr ⟨w.localData,yes⟩,
         fun h => by obtain ⟨data,yes⟩ := (sourceConflict.1 key).mp h; exact ⟨⟨[],data⟩,yes⟩⟩
      simpa [checkG06OrdinaryDispatchNat499,checkG06DispatchEnvelope499,
        checkG06LocalWire498,G06OrdinaryLocalMeaning499,root,noCycle,physical] using exactKnown
    | delayed key =>
      simpa [checkG06OrdinaryDispatchNat499,checkG06DispatchEnvelope499,
        checkG06LocalWire498,G06OrdinaryLocalMeaning499,root,noCycle,physical] using
        originalNatAvailability499 exact sourceFrame key false
    | ready key =>
      simpa [checkG06OrdinaryDispatchNat499,checkG06DispatchEnvelope499,
        checkG06LocalWire498,G06OrdinaryLocalMeaning499,root,noCycle,physical] using
        originalNatAvailability499 exact sourceFrame key true
  · have actual := (g06_raw_root_test_does_not_need_a_support_table498 p).mp root
    cases r with
    | rawRoot =>
      exact ⟨fun _ => actual,fun _ => ⟨⟨[],[]⟩,by simp [checkG06OrdinaryDispatchNat499,
        checkG06DispatchEnvelope499,checkG06LocalWire498,root]⟩⟩
    | positiveMismatch _ | delayed _ | ready _ =>
      simp [checkG06OrdinaryDispatchNat499,checkG06DispatchEnvelope499,
        checkG06LocalWire498,G06OrdinaryLocalMeaning499,root,actual]

theorem each_accepted_g06_ordinary_dispatch_is_sound_in_every_original_model499
    {p : FullProblem} {t : Table} {completed : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary completed} (exact : G06SupportExact498 source t)
    {frame : G06ReadFrame498 p} {allow : G06FrameAuthority498 p}
    (sourceFrame : G06FrameInputExact498 frame allow)
    {conflict : G06ReadConflict498} {known : G06ConflictKey498 → Prop}
    (sourceConflict : G06ConflictInputExact498 source conflict known)
    (r : G06Report498) (w : G06FiniteWitness498)
    (yes : checkG06OrdinaryDispatchNat499 p t frame conflict (.inr r) (.inr w) = true) :
    G06LocalMeaning498 source allow known r ∧
      ∀ m : I72.Model, Fits p.old.state m → G06OriginalModelEvidence498 m allow r := by
  have ordinary := (original_g06_ordinary_dispatch_exact_at_the_supplied_frame499
    exact sourceFrame sourceConflict r).mp ⟨w,yes⟩
  have genuine (a : G06OriginalSite498 p) (h : G06OrdinaryCorrelation499 a) : G06CorrelatedRead498 a := by
    obtain ⟨token,validated⟩ := (g06_nat_correlation_replays_the_real_where_clause_and_all_ordinary_heads499 a).mpr h
    exact checked_g06_nat_ordinary_correlation_uses_the_same_original_frame499 a token validated
  have meaning : G06LocalMeaning498 source allow known r := by
    cases r with
    | rawRoot => exact ordinary
    | positiveMismatch _ => exact ordinary
    | ready _ | delayed _ =>
      obtain ⟨safe,a,permitted,key,correlated,avail⟩ := ordinary
      exact ⟨safe,a,permitted,key,genuine a correlated,avail⟩
  exact ⟨meaning,fun m fit =>
    g06_independent_meaning_reflects_the_actual_frame_or_failed_head498 sourceConflict r meaning m fit⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
