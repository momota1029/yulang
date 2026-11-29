import Yulang.GeneralDeclarativeI65I74G06FiniteOwnerRoute501

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeOrigins321 (Supported restriction)
open GeneralDeclarativeWitnessOrigins350 (Table)
open GeneralDeclarativeLowerKnown321 (Tag Knows)

theorem g06_same_literal_packet_is_ready_iff_some_finite_owner_route_is_complete501
    {p : FullProblem} {next : Table} {later : Nat → Prop}
    {s : Supported p.old.state.core.current.ordinary later} (current : G06SupportExact498 s next)
    {frame : G06ReadFrame498 p} {conflict : G06ReadConflict498}
    {key : G06SiteKey498} {w : G06FiniteWitness498} {a : G06OriginalSite498 p}
    (stem : G06DecodedAvailabilityStem501 frame key w a) :
    checkG06ConcreteEnvelope499 p next frame conflict (.inr (.ready key)) (.inr w) = true ↔
    ∃ tag owners, G06OwnerKnowledge501 p.old.state.core.current.ordinary
      s.derivesFrom a.argument.lower tag owners ∧ ∀ owner ∈ owners, later owner := by
  exact (g06_with_a_decoded_stem_exactly_the_supported_availability_bit_is_accepted501
    current conflict true stem).trans
    (exists_congr (g06_original_lower_knowledge_iff_some_finite_owner_route_is_complete501 s _))

/-- The same original packet and its decoded frame are used on both sides.
A change in the conflict reader has no effect on this availability comparison. -/
theorem g06_same_literal_packet_flip_exhibits_a_newly_completed_owner_on_its_original_route501
    {p : FullProblem} {prior next : Table} {earlier later : Nat → Prop}
    {s₁ : Supported p.old.state.core.current.ordinary earlier}
    {s₂ : Supported p.old.state.core.current.ordinary later}
    (previous : G06SupportExact498 s₁ prior) (current : G06SupportExact498 s₂ next)
    (same : ∀ row origin, s₁.derivesFrom row origin ↔ s₂.derivesFrom row origin)
    (frame : G06ReadFrame498 p) (oldConflict newConflict : G06ReadConflict498)
    (key : G06SiteKey498) (w : G06FiniteWitness498)
    (thenDelayed : checkG06ConcreteEnvelope499 p prior frame oldConflict (.inr (.delayed key)) (.inr w) = true)
    (nowReady : checkG06ConcreteEnvelope499 p next frame newConflict (.inr (.ready key)) (.inr w) = true) :
    ∃ a tag owners, G06DecodedAvailabilityStem501 frame key w a ∧
      G06OwnerKnowledge501 p.old.state.core.current.ordinary s₂.derivesFrom a.argument.lower tag owners ∧
      (∀ owner ∈ owners, later owner) ∧ ∃ owner ∈ owners, ¬ earlier owner := by
  obtain ⟨a,stem,_⟩ := (g06_literal_packet_acceptance_factors_through_one_decoded_stem501
    previous frame oldConflict false key w).mp thenDelayed
  have unknown : ∀ tag : Tag, ¬ Knows (restriction s₁) a.argument.lower tag :=
    (g06_with_a_decoded_stem_exactly_the_supported_availability_bit_is_accepted501
      previous oldConflict false stem).mp thenDelayed
  have known : ∃ tag, Knows (restriction s₂) a.argument.lower tag :=
    (g06_with_a_decoded_stem_exactly_the_supported_availability_bit_is_accepted501
      current newConflict true stem).mp nowReady
  obtain ⟨tag,owners,route,done,addition⟩ :=
    g06_a_newly_known_lower_has_a_completed_finite_route_with_a_new_owner501 s₁ s₂ same _ unknown known
  exact ⟨a,tag,owners,stem,route,done,addition⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
