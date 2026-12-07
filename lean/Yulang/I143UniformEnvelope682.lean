import Yulang.I143FixedTail682
import Yulang.I143AllTypeSupport681

/-! One shared adaptive substitution across *all* observation depths
and ranks, for a supplied arbitrary concrete Common comparison. -/
namespace Yulang.I143.C682.UniformEnvelope

open Common (Ty Subtype)
open CommonFinite (producerLeAt_iff_probe producerLe_iff_probe)
open C681.AdaptiveTags (tags next next_fresh)
open C681.StableTagSupport (supported)
open C679.NoFiniteProbes (tagged)
open ModularEnvelope (Envelope)

variable {ι : Type}

theorem upper_by_one (p : Envelope ι) (U : Ty) (S : List Nat) (valid : supported U S) :
    (∀ e, Subtype (p.value e) U) ↔ Subtype (p.value (fun _ => tagged (next S))) U := by
  constructor
  · exact fun h => h _
  · intro test
    apply (p.isLeastUpper U).mpr
    intro d
    let Q := Common.observeTy d U
    have fresh : next S ∉ tags Q := fun h => next_fresh S (valid d h)
    apply (producerLe_iff_probe _ _).mpr
    intro r
    exact (producerLeAt_iff_probe _ _ _).mp
      ((p.transfer d r Q (next S) fresh).2
        ((producerLeAt_iff_probe _ _ _).mpr ((producerLe_iff_probe _ _).mp (test d) r)))

theorem lower_by_one (p : Envelope ι) (L : Ty) (S : List Nat) (valid : supported L S) :
    (∀ e, Subtype L (p.value e)) ↔ Subtype L (p.value (fun _ => tagged (next S))) := by
  constructor
  · exact fun h => h _
  · intro test
    apply (p.isGreatestLower L).mpr
    intro d
    let Q := Common.observeTy d L
    have fresh : next S ∉ tags Q := fun h => next_fresh S (valid d h)
    apply (producerLe_iff_probe _ _).mpr
    intro r
    exact (producerLeAt_iff_probe _ _ _).mp
      ((p.transfer d r Q (next S) fresh).1
        ((producerLeAt_iff_probe _ _ _).mpr ((producerLe_iff_probe _ _).mp (test d) r)))

theorem both (p : Envelope ι) (U : Ty) :
    ∃ S : List Nat, supported U S ∧
      ((∀ e, Subtype (p.value e) U) ↔ Subtype (p.value (fun _ => tagged (next S))) U) ∧
      ((∀ e, Subtype U (p.value e)) ↔ Subtype U (p.value (fun _ => tagged (next S)))) := by
  obtain ⟨S,v⟩ := C681.AllTypeSupport.any_support U
  exact ⟨S,v,upper_by_one _ _ _ v,lower_by_one _ _ _ v⟩

end Yulang.I143.C682.UniformEnvelope
