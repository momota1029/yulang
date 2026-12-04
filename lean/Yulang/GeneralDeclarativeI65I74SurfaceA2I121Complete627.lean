import Yulang.GeneralDeclarativeI65I74SurfaceA2I121Ingress627
import Yulang.GeneralDeclarativeI65I74SurfaceA2I121Reverse627

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121

theorem scoped_recursive_release_forward (bytes : ByteArray) (q : Nat) :
    ∀ f, Canonical bytes q f → ∀ c x ds, Authored f c x ds →
      ∃ w, ExactWire f c x ds w ∧ checkOriginal bytes q c w = true := by
  intro f lex c x ds src
  rw [lex.2.1]
  exact decode_and_authored_source_make_an_exact_accepted_report
    (canonical_document_bytes_are_actually_decoded lex) src

theorem scoped_canonical_recursive_release_holds627 : ScopedCanonicalRecursiveReleaseI121 := by
  intro bytes q
  exact ⟨scoped_recursive_release_forward bytes q,scoped_recursive_release_reverse bytes q⟩

/-- The agreement is attached to every accepted original report's
actual fresh round. In particular it applies to every recorded point,
without supplying a concrete path or fitting model. -/
theorem accepted_original_does_not_choose_between_k2_readings
    (bytes : ByteArray) (q : Nat) (c : Report) (w : Wire)
    (h : checkOriginal bytes q c w = true) :
    ∃ f x ds, Canonical bytes q f ∧ Authored f c x ds ∧ ExactWire f c x ds w ∧
      ∀ n, PerModelReturn f n ↔ CommonReturn f n := by
  obtain ⟨f,x,ds,lex,src,exactWire⟩ := scoped_recursive_release_reverse bytes q c w h
  have fresh : w.read.round = 1 := exactWire.2.1.2.2.2.2
  exact ⟨f,x,ds,lex,src,exactWire,fun n =>
    k2_readings_agree_on_the_fresh_principal_fragment f n w.read fresh⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
