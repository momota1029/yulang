import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Goal622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

theorem decoded_bytes_are_exact (bytes : ByteArray) (f : File)
    (h : decode bytes = some f) : bytes = (sourceText f).toUTF8 := by
  unfold decode at h
  obtain ⟨text,ht,h⟩ := Option.bind_eq_some_iff.mp h
  have hbytes : text.toUTF8 = bytes := by
    unfold String.fromUTF8? at ht
    split at ht
    · cases ht
      rfl
    · contradiction
  obtain ⟨body,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rows,_,h⟩ := Option.bind_eq_some_iff.mp h
  change (if (sourceText rows.flatten == text) = true then some rows.flatten else none) = some f at h
  split at h
  · rename_i exactSpell
    have eq : rows.flatten = f := Option.some.inj h
    rw [← eq,beq_iff_eq.mp exactSpell,hbytes]
  · contradiction

/-- First outstanding completeness seam of the frozen target beyond
the succeeding UTF-8 fixture: all grammar-admitted canonical originals
must be consumed by the new scanner. No checker's success is assumed. -/
def CanonicalByteIngress622 : Prop :=
  ∀ bytes f q, CanonicalSource bytes f q → decode bytes = some f

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
