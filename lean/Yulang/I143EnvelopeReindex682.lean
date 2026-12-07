import Yulang.I143UniformEnvelope682

/-! Arbitrary binder identification preserves universal one-sided
comparisons for the certified grammar. This does not alter authored
names or claim equality of pointwise typings/probe unions. -/
namespace Yulang.I143.C682.ModularEnvelope

open Common (Ty Subtype)

variable {ι κ : Type}

def Envelope.reindex (p : Envelope ι) (f : ι → κ) : Envelope κ where
  value e := p.value (e ∘ f)
  lower := p.lower
  upper := p.upper
  brackets e := p.brackets (e ∘ f)
  transfer d r Q i fresh := p.transfer d r Q i fresh

theorem Envelope.upper_reindex (p : Envelope ι) (f : ι → κ) (U : Ty) :
    (∀ e, Subtype (p.value e) U) ↔ (∀ e', Subtype (p.value (e' ∘ f)) U) :=
  (p.isLeastUpper U).trans ((p.reindex f).isLeastUpper U).symm

theorem Envelope.lower_reindex (p : Envelope ι) (f : ι → κ) (L : Ty) :
    (∀ e, Subtype L (p.value e)) ↔ (∀ e', Subtype L (p.value (e' ∘ f))) :=
  (p.isGreatestLower L).trans ((p.reindex f).isGreatestLower L).symm

/-- All binder indices may be assigned the *same* value for purposes
of this one-sided universal comparison. That still quantifies over
every actual type, not a fixed finite global set of test types. -/
theorem Envelope.upper_diagonal (p : Envelope ι) (U : Ty) :
    (∀ e, Subtype (p.value e) U) ↔ ∀ x, Subtype (p.value (fun _ => x)) U :=
  (p.upper_reindex (fun _ => ()) U).trans
    ⟨fun h x => h (fun _ => x),fun h e => h (e ())⟩

theorem Envelope.lower_diagonal (p : Envelope ι) (L : Ty) :
    (∀ e, Subtype L (p.value e)) ↔ ∀ x, Subtype L (p.value (fun _ => x)) :=
  (p.lower_reindex (fun _ => ()) L).trans
    ⟨fun h x => h (fun _ => x),fun h e => h (e ())⟩

end Yulang.I143.C682.ModularEnvelope
