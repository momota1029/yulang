import Yulang.I143LegacyEnvelopeBarrier688

/-! The same authenticated valuation is now consumed by the first field
and its correlated second observation. The right-hand occurrence is not
silently re-generalized: the one bottom assignment for the independent
union slot is used at both occurrences. This supplies the semantic slice
needed by a future raw-record resume adapter, not a new resume adapter. -/
namespace Yulang.I143.C688.MaskedRecordPayload
open Common (Ty Subtype rowLe)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags)
open C682.CovariantChannels (Channel view view_support variant_target pair_target)
open ProducerContextual (Head)
open MaskedEnvelope (Cert)

def variant (label : Nat) (p : Cert ι false) : Cert ι false where
  value e := Common.variant label (p.value e)
  bound := Common.variant label p.bound
  sample := p.sample
  ordered e := (Common.common_variant_iff label _ _).mpr (p.ordered e)
  transfer depth r Q j fresh yes := by
    cases depth with
    | zero => exact yes
    | succ d =>
      change ProducerLeAt rowLe r Q (.variant label (Common.observeTy d (p.value (p.sample j)))) at yes
      change ProducerLeAt rowLe r Q (.variant label (Common.observeTy d p.bound))
      obtain ⟨fixed,h⟩ := (variant_target _ _ _ _).mp yes
      exact (variant_target _ _ _ _).mpr ⟨fixed,p.transfer d r _ j
        (fun z => fresh (view_support (.variant label) Q z)) h⟩

def withObservedSlot (p : Cert ι false) (b : ι) (bottom : ∀ j, p.sample j b = .bottom) :
    Cert ι false where
  value e := Common.pair (p.value e) (e b)
  bound := Common.pair p.bound .bottom
  sample := p.sample
  ordered e := (Common.common_pair_iff _ _ _ _).mpr
    ⟨p.ordered e,CommonEffectTypeNormalisation.bottom_subtype _⟩
  transfer depth r Q j fresh yes := by
    cases depth with
    | zero => exact yes
    | succ d =>
      change ProducerLeAt rowLe r Q (.pair (Common.observeTy d (p.value (p.sample j)))
        (Common.observeTy d (p.sample j b))) at yes
      change ProducerLeAt rowLe r Q (.pair (Common.observeTy d p.bound) (Common.observeTy d .bottom))
      obtain ⟨fixed,left,right⟩ := (pair_target _ _ _ _).mp yes
      exact (pair_target _ _ _ _).mpr ⟨fixed,
        p.transfer d r _ j (fun z => fresh (view_support .first Q z)) left,
        by simpa only [bottom] using right⟩

def seed := C682.ModularEnvelope.template SplitSampling.templ
def samplePair (label : Nat) : Cert (Unit ⊕ Unit) false :=
  withObservedSlot (variant label (MaskedEnvelope.orIndependent
    (MaskedEnvelope.ordinary (PolarEnvelope.fromBoth seed false)))) (.inr ()) (fun _ => rfl)

def rawField (label : Nat) (A B : Ty) : Ty :=
  Common.pair (.union (Common.variant label (SplitSampling.f A)) (Common.variant label B)) B

theorem equivalent_view (label : Nat) (A B : Ty) :
    Common.Equivalent (rawField label A B) ((samplePair label).value (Sum.elim (fun _ => A) (fun _ => B))) := by
  have h := SameHeadFactor.variants true label (SplitSampling.f A) B
  exact ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨h.1,Common.subtype_refl _⟩,
    (Common.common_pair_iff _ _ _ _).mpr ⟨h.2,Common.subtype_refl _⟩⟩

theorem exact_field (label : Nat) (R : Ty) :
    (∀ A B, Subtype R (rawField label A B)) ↔
      Subtype R (Common.pair (Common.variant label SplitSampling.lower) .bottom) := by
  have h := MaskedEnvelope.lower_complete (samplePair label) R
  constructor
  · intro p
    apply h.mp
    intro v
    have q := (equivalent_view label (v (.inl ())) (v (.inr ()))).1
    have keep : (Sum.elim (fun _ : Unit => v (.inl ())) (fun _ : Unit => v (.inr ()))) = v := by
      funext x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    rw [keep] at q
    exact Common.subtype_trans (p _ _) q
  · intro p A B
    exact Common.subtype_trans (h.mpr p _) (equivalent_view label A B).2

end Yulang.I143.C688.MaskedRecordPayload
