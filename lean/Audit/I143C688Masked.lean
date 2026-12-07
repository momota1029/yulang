import Yulang.I143MaskedEnvelope688
import Audit.I143C688SplitSampling

namespace Yulang.I143.C688.MaskedAudit
open Common (Ty Subtype rowEmpty)
open C682.ModularEnvelope (template)
open MaskedEnvelope
open C679.NoFiniteProbes (tagged)

def seed := template SplitSampling.templ
def lower := orIndependent (ordinary (PolarEnvelope.fromBoth seed false))
def upper := andIndependent (ordinary (PolarEnvelope.fromBoth seed true))
def twice := orIndependent lower

theorem exact_authored_payload (R : Ty) :
    (∀ A B, Subtype R (SplitSampling.whole A B)) ↔ Subtype R SplitSampling.lower := by
  have h := lower_complete lower R
  exact ⟨fun f => h.mp (fun v => f (v (.inl ())) (v (.inr ()))),
    fun f A B => h.mpr f (Sum.elim (fun _ => A) (fun _ => B))⟩

theorem exact_dual (R : Ty) :
    (∀ A B, Subtype (.inter (SplitSampling.f A) B) R) ↔
    Subtype (Common.arrow .bottom rowEmpty .top rowEmpty) R := by
  have h := upper_complete upper R
  exact ⟨fun f => h.mp (fun v => f (v (.inl ())) (v (.inr ()))),
    fun f A B => h.mpr f (Sum.elim (fun _ => A) (fun _ => B))⟩

theorem two_masks_are_one_valuation (j : Nat) :
    twice.sample j (.inl (.inl ())) = tagged j ∧
    twice.sample j (.inl (.inr ())) = .bottom ∧
    twice.sample j (.inr ()) = .bottom := ⟨rfl,rfl,rfl⟩

end Yulang.I143.C688.MaskedAudit

#print axioms Yulang.I143.C688.MaskedEnvelope.orIndependent
#print axioms Yulang.I143.C688.MaskedEnvelope.andIndependent
#print axioms Yulang.I143.C688.MaskedEnvelope.lower_complete
#print axioms Yulang.I143.C688.MaskedEnvelope.upper_complete
#print axioms Yulang.I143.C688.MaskedAudit.exact_authored_payload
#print axioms Yulang.I143.C688.MaskedAudit.exact_dual
#print axioms Yulang.I143.C688.MaskedAudit.two_masks_are_one_valuation
