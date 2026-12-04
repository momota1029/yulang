import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Ingress628
import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Lex628
import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Origin628

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122

theorem scoped_projection_defaults_forward (bytes : ByteArray) (q : Nat) :
    ∀ f, Canonical bytes q f → ∀ c x, Authored f c x →
      ∃ w, ExactWire f c x w ∧ checkOriginal bytes q c w = true := by
  intro f lex c x src
  rw [lex.2.1]
  exact decoded_authored_has_a_checked_report (canonical_source_decodes lex) src

theorem scoped_projection_defaults_reverse (bytes : ByteArray) (q : Nat)
    (c : Claim) (w : Wire) (h : checkOriginal bytes q c w = true) :
    ∃ f a, Canonical bytes q f ∧ Authored f c a ∧ ExactWire f c a w := by
  have run : (I122.decode bytes >>= fun f => realize f q) = some (c,w) := of_decide_eq_true h
  obtain ⟨f,decoded,realized⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨same,a,origin⟩ := realized_projection_report_recovers_authored_source realized
  rw [same] at realized
  have other := authored_realizes_after_ordinary_projection_and_release origin
  have exactW : w = expectedWire f c a :=
    (Prod.mk.inj (Option.some.inj (realized.symm.trans other))).2
  exact ⟨f,a,same.symm ▸ decoded_is_canonical decoded,origin,
    exactW.symm ▸ expected_wire_exact f c a⟩

theorem scoped_canonical_projection_defaults_holds628 : ScopedCanonicalProjectionDefaultsI122 := by
  intro bytes q
  exact ⟨scoped_projection_defaults_forward bytes q,scoped_projection_defaults_reverse bytes q⟩

/-- No distinct report, reservation, or use of a default can be
silently substituted for the complete deterministic attestation. -/
theorem different_projection_report_is_refused {bytes : ByteArray} {q : Nat}
    {c c' : Claim} {w w' : Wire} (good : checkOriginal bytes q c w = true)
    (different : (c',w') ≠ (c,w)) : checkOriginal bytes q c' w' = false := by
  cases test : checkOriginal bytes q c' w' with
  | false => rfl
  | true =>
    have a : (I122.decode bytes >>= fun f => realize f q) = some (c,w) := of_decide_eq_true good
    have b : (I122.decode bytes >>= fun f => realize f q) = some (c',w') := of_decide_eq_true test
    exact False.elim (different (Option.some.inj (b.symm.trans a)))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122
