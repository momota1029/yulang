import Yulang.I143MaskedEnvelope688

/-! The checked all-fresh transfer interface itself is insufficient at
this factored payload, not merely an incomplete AST parser. No bound
satisfies the old certificate fields for this denotation. -/
namespace Yulang.I143.C688.LegacyEnvelopeBarrier
open Common (Ty Subtype rowLe)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open C681.AdaptiveTags (tags next next_fresh)
open C679.NoFiniteProbes (tagged)
open SplitSampling (whole lower probeSource)
open PolarEnvelope (Cert)

theorem no_old_certificate (p : Cert (Unit ⊕ Unit) false)
    (denote : ∀ e, p.value e = whole (e (.inl ())) (e (.inr ()))) : False := by
  have bounded : Subtype p.bound lower := (SplitSampling.lower_exact p.bound).mp fun A B => by
    have z := p.ordered (Sum.elim (fun _ => A) (fun _ => B))
    change Subtype p.bound (p.value _) at z
    rw [denote] at z
    exact z
  let Q := Common.observeTy 1 probeSource
  let j := next (tags Q)
  have entered : ProducerLeAt rowLe 0 Q (Common.observeTy 1 (whole (tagged j) (tagged j))) :=
    SplitSampling.sample_compare 1 0 j
  have old := p.transfer 1 0 Q j (next_fresh _) (by
    change ProducerLeAt rowLe 0 Q (Common.observeTy 1 (p.value (fun _ => tagged j)))
    simpa only [denote] using entered)
  have b := (CommonFinite.producerLe_iff_probe _ _).mp (bounded 1) 0
  have final : ProducerLeAt rowLe 0 Q (Common.observeTy 1 lower) :=
    (producerLeAt_iff_probe _ _ _).mpr fun e o h =>
      (producerLeAt_iff_probe _ _ _).mp old e o (b e o h)
  exact SplitSampling.diagonal_lower_rejected.2 final

end Yulang.I143.C688.LegacyEnvelopeBarrier
