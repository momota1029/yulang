import Yulang.GeneralDeclarativeI65I74I107ConcreteCentreCarrier554

namespace Yulang.I107FixedGoals550.CentreAliasControl554

open CommonNominalFullCarrier (Ty Subtype)
open CommonNominalFullDemand (producerLe_iff_probe ProbeAt ProbeStep MaskedProbeStep Environment ProducerLe)
open AbstractSourceCentres554
open ConcreteCentreCarrier554 (carrierJoinOrder554)

theorem coarse_source_keys_require_at_least_the_crossings_of_any_given_refinement554
    {α : Type} (J : JoinOrder554 α) {n p q : Nat}
    (fine : Fin n → Fin p) (coarsen : Fin p → Fin q) (ws : Fin n → List (α × α))
    (coarseFeasible : ∃ coarse, fitsOriginalKeys554 J (coarsen ∘ fine) ws coarse) :
    ∃ v, fitsOriginalKeys554 J fine ws v := by
  obtain ⟨coarse,fit⟩ := coarseFeasible
  exact ⟨coarse ∘ coarsen,fit⟩

private theorem top_not_below_bottom554 : ¬ Subtype .top .bottom := by
  intro h
  let env : Environment Common.Row := ⟨fun _ => .bottom,fun _ => []⟩
  have h' : ProducerLe Common.rowLe .top .bottom := h 0
  have bad := (producerLe_iff_probe _ _).mp h' 0 env (.role 0) (by simp [ProbeAt,ProbeStep,MaskedProbeStep])
  simp [ProbeAt,ProbeStep,MaskedProbeStep] at bad

def oppositePointTypes554 (k : Fin 2) : Ty :=
  if k.val = 0 then .bottom else .top

def oppositePointSlots554 (k : Fin 2) : List (Ty × Ty) :=
  [(oppositePointTypes554 k,oppositePointTypes554 k)]

theorem independently_realizable_slots_can_fail_when_their_source_centres_are_identified554 :
    (∃ v, fitsOriginalKeys554 carrierJoinOrder554 id oppositePointSlots554 v) ∧
    ¬ (∃ v, fitsOriginalKeys554 carrierJoinOrder554 (fun _ : Fin 2 => (0 : Fin 1)) oppositePointSlots554 v) := by
  constructor
  · refine ⟨oppositePointTypes554,?_⟩
    intro k w present
    have e : w = (oppositePointTypes554 k,oppositePointTypes554 k) := by
      simpa [oppositePointSlots554] using present
    subst w
    exact ⟨CommonNominalFullCarrier.subtype_refl _,CommonNominalFullCarrier.subtype_refl _⟩
  · intro linked
    apply top_not_below_bottom554
    have checks := (keyed_realization_is_equivalent_to_all_same_key_crossings554
      carrierJoinOrder554 (fun _ : Fin 2 => (0 : Fin 1)) oppositePointSlots554).mp linked
    exact checks 1 0 rfl (.top,.top) (by simp [oppositePointSlots554,oppositePointTypes554])
      (.bottom,.bottom) (by simp [oppositePointSlots554,oppositePointTypes554])

end Yulang.I107FixedGoals550.CentreAliasControl554
