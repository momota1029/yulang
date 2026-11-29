import Yulang.GeneralDeclarativeI65I74G06FixedGoal500

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeOrigins321 (Supported)
open GeneralDeclarativeWitnessOrigins350 (Table attach)
open GeneralDeclarativeI65 (DeepHeadMeaning deep_heads_sound)
open CommonRoleOutermostResolver (All₂)
open OpenTail414 (attachment_membership_guard_is_exact496)

def g06AvailabilityReport500 (ready : Bool) (key : G06SiteKey498) : G06Report498 :=
  if ready then .ready key else .delayed key

theorem accepted_g06_availability_uses_the_one_decoded_original_head_and_where_in_each_fit500
    {p : FullProblem} {t : Table} {completed : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary completed} (support : G06SupportExact498 source t)
    {frame : G06ReadFrame498 p} {allowed : G06FrameAuthority498 p}
    (authority : G06FrameInputExact498 frame allowed)
    (conflict : G06ReadConflict498) (ready : Bool) (key : G06SiteKey498)
    (w : G06FiniteWitness498)
    (yes : checkG06ConcreteEnvelope499 p t frame conflict
      (.inr (g06AvailabilityReport500 ready key)) (.inr w) = true) :
    ∃ a : G06OriginalSite498 p, frame w.original = some a ∧ allowed a ∧ a.key = key ∧
      G06CorrelatedRead498 a ∧ ∀ m : I72.Model, Fits p.old.state m →
        All₂ (DeepHeadMeaning p.old.state.core m a.frame.input)
          p.old.root.demand.arguments a.frame.decl.head ∧ G06SameFrameEvidence498 m a := by
  have physical := (attachment_membership_guard_is_exact496 ..).mpr support.1
  by_cases root : checkG06ActualRawRoot498 p = true
  · cases ready <;>
      simp [checkG06ConcreteEnvelope499,checkG06DispatchEnvelope499,
        checkG06LocalWire498,root,g06AvailabilityReport500] at yes
  · have checked :
        checkG06NamedAvailability498 p t frame checkG06ExactCorrelationNat499 key ready w = true := by
      cases ready <;>
        simpa [checkG06ConcreteEnvelope499,checkG06DispatchEnvelope499,
          checkG06LocalWire498,root,physical,g06AvailabilityReport500] using yes
    cases invoked : frame w.original with
    | none => simp [checkG06NamedAvailability498,invoked] at checked
    | some a =>
      simp only [checkG06NamedAvailability498,invoked,Bool.and_eq_true,decide_eq_true_eq] at checked
      have authorized := (authority a).mpr ⟨w.original,invoked⟩
      have read := (original_g06_correlation_has_its_own_exact_finite_nat_reader499 allowed).1
        a w.localData authorized checked.2.1
      exact ⟨a,rfl,authorized,checked.1,read,fun m fit =>
        ⟨deep_heads_sound read.2.1 m fit,g06_real_frame_preserves_all_where_arguments_in_one_model498 read m fit⟩⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
