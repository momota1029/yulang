import Yulang.GeneralDeclarativeI65I74G06FixedReceiptModel500

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (Supported restriction backed_iff)
open GeneralDeclarativeLowerKnown321 (Knows knows_mono)
open GeneralDeclarativeWitnessOrigins350 (Table attach)
open OpenTail414 (checkProjectedConstructor496 attachment_membership_guard_is_exact496)

theorem g06_same_provenance_and_more_completed_owners_grow_the_supported_rows501
    {s : GeneralDeclarativeHead320.State} {earlier later : Nat → Prop} (first : Supported s earlier) (last : Supported s later)
    (same : ∀ row origin, first.derivesFrom row origin ↔ last.derivesFrom row origin)
    (growth : ∀ owner, earlier owner → later owner) :
    (restriction first).equations ⊆ (restriction last).equations := by
  intro row present
  obtain ⟨origin,proof,available⟩ := (backed_iff first row).mp present
  refine (backed_iff last row).mpr ⟨origin,(same row origin).mp proof,?_⟩
  cases available with
  | source => exact .source
  | completed ownerDone => exact .completed (growth _ ownerDone)

theorem g06_exact_tables_preserve_positive_lower_tests_under_supported_row_inclusion501
    {p : FullProblem} {t₁ t₂ : Table} {d₁ d₂ : Nat → Prop}
    {s₁ : Supported p.old.state.core.current.ordinary d₁}
    {s₂ : Supported p.old.state.core.current.ordinary d₂}
    (first : G06SupportExact498 s₁ t₁) (last : G06SupportExact498 s₂ t₂)
    (rows : (restriction s₁).equations ⊆ (restriction s₂).equations) (slot : Nat)
    (positive : checkProjectedConstructor496 p.old.state.core.current.ordinary t₁ slot = true) :
    checkProjectedConstructor496 p.old.state.core.current.ordinary t₂ slot = true := by
  obtain ⟨tag,known⟩ := (g06_positive_lower_test_is_exact_for_independent_support498 first slot).mp positive
  exact (g06_positive_lower_test_is_exact_for_independent_support498 last slot).mpr
    ⟨tag,knows_mono (s := restriction s₁) (t := restriction s₂) rfl rows known⟩

/-- The packet can be an availability witness only if this independent
stem was successfully read. Missing data are not themselves a delayed result. -/
def G06DecodedAvailabilityStem501 {p : FullProblem} (frame : G06ReadFrame498 p)
    (key : G06SiteKey498) (w : G06FiniteWitness498) (a : G06OriginalSite498 p) : Prop :=
  ¬ RootCycle p.old.state p.old.root ∧ frame w.original = some a ∧
  a.key = key ∧ checkG06ExactCorrelationNat499 a w.localData = true

theorem g06_literal_packet_acceptance_factors_through_one_decoded_stem501
    {p : FullProblem} {t : Table} {d : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary d} (support : G06SupportExact498 source t)
    (frame : G06ReadFrame498 p) (conflict : G06ReadConflict498)
    (ready : Bool) (key : G06SiteKey498) (w : G06FiniteWitness498) :
    checkG06ConcreteEnvelope499 p t frame conflict
      (.inr (g06AvailabilityReport500 ready key)) (.inr w) = true ↔
      ∃ a : G06OriginalSite498 p, G06DecodedAvailabilityStem501 frame key w a ∧
        checkProjectedConstructor496 p.old.state.core.current.ordinary t a.argument.lower = ready := by
  have attached := (attachment_membership_guard_is_exact496 ..).mpr support.1
  cases root : checkG06ActualRawRoot498 p
  · have raw : ¬ RootCycle p.old.state p.old.root := by
      intro cycle
      have yes := (g06_raw_root_test_does_not_need_a_support_table498 p).mpr cycle
      rw [root] at yes
      contradiction
    cases invoked : frame w.original with
    | none =>
      cases ready <;> simp [checkG06ConcreteEnvelope499,checkG06DispatchEnvelope499,checkG06LocalWire498,
        root,attached,g06AvailabilityReport500,checkG06NamedAvailability498,G06DecodedAvailabilityStem501,invoked]
    | some a =>
      cases ready <;> simp [checkG06ConcreteEnvelope499,checkG06DispatchEnvelope499,checkG06LocalWire498,
        root,attached,g06AvailabilityReport500,checkG06NamedAvailability498,G06DecodedAvailabilityStem501,invoked,raw,
        and_assoc]
  · have actual := (g06_raw_root_test_does_not_need_a_support_table498 p).mp root
    cases ready <;> simp [checkG06ConcreteEnvelope499,checkG06DispatchEnvelope499,checkG06LocalWire498,
      root,g06AvailabilityReport500,G06DecodedAvailabilityStem501,actual]

theorem g06_with_a_decoded_stem_exactly_the_supported_availability_bit_is_accepted501
    {p : FullProblem} {t : Table} {d : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary d} (support : G06SupportExact498 source t)
    {frame : G06ReadFrame498 p} (conflict : G06ReadConflict498)
    (ready : Bool) {key : G06SiteKey498} {w : G06FiniteWitness498}
    {a : G06OriginalSite498 p} (stem : G06DecodedAvailabilityStem501 frame key w a) :
    checkG06ConcreteEnvelope499 p t frame conflict
      (.inr (g06AvailabilityReport500 ready key)) (.inr w) = true ↔
      if ready then ∃ tag, Knows (restriction source) a.argument.lower tag
      else ∀ tag, ¬ Knows (restriction source) a.argument.lower tag := by
  have factor := g06_literal_packet_acceptance_factors_through_one_decoded_stem501 support
    frame conflict ready key w
  have one : (∃ b, G06DecodedAvailabilityStem501 frame key w b ∧
      checkProjectedConstructor496 p.old.state.core.current.ordinary t b.argument.lower = ready) ↔
      checkProjectedConstructor496 p.old.state.core.current.ordinary t a.argument.lower = ready := by
    constructor
    · rintro ⟨b,read,bit⟩
      have e := Option.some.inj (read.2.1.symm.trans stem.2.1)
      exact e ▸ bit
    · exact fun bit => ⟨a,stem,bit⟩
  refine factor.trans (one.trans ?_)
  cases ready
  · exact g06_negative_lower_test_is_exact_for_independent_support498 support a.argument.lower
  · exact g06_positive_lower_test_is_exact_for_independent_support498 support a.argument.lower

theorem g06_literal_ready_persists_and_literal_delay_reflects_under_backed_row_growth501
    {p : FullProblem} {t₁ t₂ : Table} {d₁ d₂ : Nat → Prop}
    {s₁ : Supported p.old.state.core.current.ordinary d₁}
    {s₂ : Supported p.old.state.core.current.ordinary d₂}
    (first : G06SupportExact498 s₁ t₁) (last : G06SupportExact498 s₂ t₂)
    (rows : (restriction s₁).equations ⊆ (restriction s₂).equations)
    (frame : G06ReadFrame498 p) (conflict₁ conflict₂ : G06ReadConflict498)
    (key : G06SiteKey498) (w : G06FiniteWitness498) :
    (checkG06ConcreteEnvelope499 p t₁ frame conflict₁ (.inr (.ready key)) (.inr w) = true →
     checkG06ConcreteEnvelope499 p t₂ frame conflict₂ (.inr (.ready key)) (.inr w) = true) ∧
    (checkG06ConcreteEnvelope499 p t₂ frame conflict₂ (.inr (.delayed key)) (.inr w) = true →
     checkG06ConcreteEnvelope499 p t₁ frame conflict₁ (.inr (.delayed key)) (.inr w) = true) := by
  let fg := @ g06_literal_packet_acceptance_factors_through_one_decoded_stem501
  have grow := g06_exact_tables_preserve_positive_lower_tests_under_supported_row_inclusion501 first last rows
  constructor
  · intro yes
    obtain ⟨a,stem,bit⟩ := (fg first frame conflict₁ true key w).mp yes
    exact (fg last frame conflict₂ true key w).mpr ⟨a,stem,grow a.argument.lower bit⟩
  · intro yes
    obtain ⟨a,stem,bit⟩ := (fg last frame conflict₂ false key w).mp yes
    apply (fg first frame conflict₁ false key w).mpr
    refine ⟨a,stem,Bool.eq_false_iff.mpr ?_⟩
    intro opposite
    have bad := grow a.argument.lower opposite
    rw [bit] at bad
    contradiction

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
