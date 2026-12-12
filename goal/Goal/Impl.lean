import Goal.LegacyInference
import Goal.MixedForm

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.Impl

/-- Preserve every previously successful public return. A negative
result from the former caller is not a type error until the verified
canonical source preparation and exact signer have also failed. -/
def infer (env : Env) (source : Expr) : Except InferError Scheme :=
  match inferLegacyUncapped env source with
  | .ok s => .ok s
  | .error _ => PreparedScope.inferCanonical env source

theorem keepLegacy (env : Env) (source : Expr) (s : Scheme)
    (kept : inferLegacy env source = .ok s) : infer env source = .ok s := by
  simp [infer,inferLegacyUncapped_eq,kept]

theorem keepBase (env : Env) (source : Expr) (s : Scheme)
    (kept : inferBase env source = .ok s) : infer env source = .ok s :=
  keepLegacy env source s (keepBaseLegacy env source s kept)

theorem implemented_returns_are_sound : Sound infer := by
  intro env source s actual
  cases earlier : inferLegacy env source with
  | error why => exact PreparedScope.canonical_sound _ _ _ (by simpa [infer,inferLegacyUncapped_eq,earlier] using actual)
  | ok old =>
    have eq : old = s := by simpa [infer,inferLegacyUncapped_eq,earlier] using actual
    subst old
    exact legacy_returns_are_sound _ _ _ earlier

theorem complete_infer : Complete infer := by
  intro env source target typed
  cases earlier : inferLegacy env source with
  | ok s => exact ⟨s,keepLegacy _ _ _ earlier⟩
  | error why =>
    obtain ⟨s,got⟩ := PreparedScope.canonical_complete env source target typed
    exact ⟨s,by simpa only [infer,inferLegacyUncapped_eq,earlier] using got⟩

theorem public_returned_principal (env : Env) (source : Expr) (s : Scheme)
    (returned : infer env source = .ok s) (t : MonoTy) (typed : Typing env source t) :
    ∃ u, s.Instance u ∧ Subtype u t := by
  cases earlier : inferLegacy env source with
  | ok old =>
    have eq : old = s := by simpa [infer,inferLegacyUncapped_eq,earlier] using returned
    subst old
    exact ApplyPrincipal.legacy_returned_is_principal _ _ _ earlier t typed
  | error why =>
    exact PreparedScope.canonical_returned_principal _ _ _ (by simpa [infer,inferLegacyUncapped_eq,earlier] using returned) t typed

theorem principal_infer : Principal infer := by
  intro env source target typed
  obtain ⟨s,returned⟩ := complete_infer env source target typed
  obtain ⟨u,inst,lower⟩ := public_returned_principal env source s returned target typed
  exact ⟨s,u,returned,inst,lower⟩

#print axioms infer
#print axioms implemented_returns_are_sound
#print axioms complete_infer
#print axioms principal_infer

end Yulang.Goal.Impl
