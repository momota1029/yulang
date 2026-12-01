import Yulang.GeneralDeclarativeI65I74I107AbstractSourceCentres554
import Yulang.CommonNominalFullConstructors

namespace Yulang.I107FixedGoals550.ConcreteCentreCarrier554

open Core.PresenceGeneration (TyTerm Comp)
open CommonNominalFullCarrier (Ty Subtype)
open CommonNominalFullDemand (producerLe_iff_probe ProbeAt ProbeStep MaskedProbeStep)
open AbstractSourceCentres554

private theorem bottom_le_carrier554 (x : Ty) : Subtype .bottom x := by
  intro d
  apply (producerLe_iff_probe _ _).mpr
  intro rank env obs _
  change ProbeAt Common.rowLe rank env .bottom obs
  cases rank <;> cases obs <;> simp [ProbeAt,ProbeStep,MaskedProbeStep]

def carrierJoinOrder554 : JoinOrder554 Ty where
  le := Subtype
  reflexive := CommonNominalFullCarrier.subtype_refl
  transitive := CommonNominalFullCarrier.subtype_trans
  bottom := .bottom
  bottomLe := bottom_le_carrier554
  join := .union
  joinExact := CommonNominalFullCarrier.common_union_is_join

abbrev Assignment := Nat → Comp CommonNominalFullCarrier.model

def writtenWindowTypes554 {n : Nat} (m : Assignment) (ws : Fin n → List (TyTerm Nat × TyTerm Nat))
    (k : Fin n) : List (Ty × Ty) :=
  (ws k).map fun w => (w.1.eval CommonNominalFullCarrier.model m,w.2.eval CommonNominalFullCarrier.model m)

theorem actual_full_carrier_has_a_common_type_at_each_supplied_centre_iff_all_linked_windows_cross554
    {n p : Nat} (m : Assignment) (keys : Fin n → Fin p) (ws : Fin n → List (TyTerm Nat × TyTerm Nat)) :
    (∃ values : Fin p → Ty,
      ∀ k, ∀ w ∈ ws k,
        Subtype (w.1.eval CommonNominalFullCarrier.model m) (values (keys k)) ∧
        Subtype (values (keys k)) (w.2.eval CommonNominalFullCarrier.model m)) ↔
    (∀ k l, keys k = keys l → ∀ a ∈ ws k, ∀ b ∈ ws l,
      Subtype (a.1.eval CommonNominalFullCarrier.model m) (b.2.eval CommonNominalFullCarrier.model m)) := by
  have h := keyed_realization_is_equivalent_to_all_same_key_crossings554 carrierJoinOrder554 keys
    (writtenWindowTypes554 m ws)
  constructor
  · rintro ⟨v,fit⟩ k l keysEq a ha b hb
    have all := h.mp ⟨v,by
      intro i c hc
      obtain ⟨window,present,rfl⟩ := List.mem_map.mp hc
      exact fit i window present⟩
    exact all k l keysEq _ (List.mem_map.mpr ⟨a,ha,rfl⟩) _ (List.mem_map.mpr ⟨b,hb,rfl⟩)
  · intro all
    obtain ⟨v,fit⟩ := h.mpr (by
      intro k l keysEq a ha b hb
      obtain ⟨lo,loIn,rfl⟩ := List.mem_map.mp ha
      obtain ⟨hi,hiIn,rfl⟩ := List.mem_map.mp hb
      exact all k l keysEq lo loIn hi hiIn)
    exact ⟨v,fun k w hw => fit k _ (List.mem_map.mpr ⟨w,hw,rfl⟩)⟩

end Yulang.I107FixedGoals550.ConcreteCentreCarrier554
