import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Goal622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

/-- Wire syntax cannot rescue failed lowering of these same bytes and use. -/
theorem decoder_then_realization_rejects623 {bytes : ByteArray} {f : File} {q : Nat}
    (hf : decode bytes = some f) (hr : realize f q = none) (c : Claim) (w : Wire) :
    checkOriginal bytes q c w = false := by
  cases h : checkOriginal bytes q c w with
  | false => rfl
  | true =>
    have real : (decode bytes >>= fun ff => realize ff q) = some (c,w) :=
      of_decide_eq_true h
    obtain ⟨ff,he,hw⟩ := Option.bind_eq_some_iff.mp real
    have eq : ff = f := Option.some.inj (he.symm.trans hf)
    subst ff
    have absurd := hr.symm.trans hw
    cases absurd
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
