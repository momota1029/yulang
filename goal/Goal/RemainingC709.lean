import Goal.ApplyPrincipal

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.RemainingC709

def blank : Env := ⟨[],[]⟩
def remainingArms : List (Pattern × Expr) :=
  [(.wildcard,.lit .unit),(.bind,.var 0)]
def multiDefault : Expr := .lam (.caseE (.lit .unit) remainingArms)

/-- The fixed judgment checks the second arm even when the first arm is
a default. Its local type is the actual Unit scrutinee, not an enum. -/
theorem still_missing_source_is_typed : Typing blank multiDefault (.arrow .any .unit) := by
  apply LocalTyping.lam
  apply ClosedCase.localTypingWithCover blank _ (.lit .unit) .unit .unit remainingArms (by simp [remainingArms])
  · exact Or.inl ⟨(.wildcard,.lit .unit),List.mem_cons_self,rfl⟩
  · exact LocalTyping.lit
  · exact ArmsTyping.cons (locals := []) rfl (LocalTyping.lit (value := .unit))
      (ArmsTyping.cons (locals := [.unit]) rfl (LocalTyping.var rfl BindingTyping.mono) ArmsTyping.nil)

theorem all_default_multiarm_now_returns :
    ∃ scheme, Impl.infer blank multiDefault = .ok scheme := by
  exact Impl.complete_infer _ _ _ still_missing_source_is_typed

theorem all_default_actual_result_is_principal :
    ∃ scheme, Impl.infer blank multiDefault = .ok scheme ∧
      ∀ t, Typing blank multiDefault t → ∃ u, scheme.Instance u ∧ Subtype u t := by
  obtain ⟨scheme,hit⟩ := all_default_multiarm_now_returns
  exact ⟨scheme,hit,ApplyPrincipal.returned_is_principal _ _ _ hit⟩

/-- For the actual inference entry the fixed goal now has a single missing
implication: declarative typing must yield an actual return. Neither the
fixed theorem nor the definition of principal type is altered. -/
theorem fixed_goal_iff_completeness :
    (Sound Impl.infer ∧ Complete Impl.infer ∧ Principal Impl.infer) ↔ Complete Impl.infer :=
  ⟨fun proved => proved.2.1,fun route =>
    ⟨Impl.implemented_returns_are_sound,route,ApplyPrincipal.principal_if_complete route⟩⟩

#guard ExprEquality.same multiDefault multiDefault
#guard !ExprEquality.same multiDefault
  (.lam (.caseE (.lit .unit) [(.wildcard,.lit .unit),(.wildcard,.lit .unit)]))

private def intSig : Signature := ⟨0,.int⟩
private def withInt : Env := ⟨[intSig],[]⟩
private def usedAlias : Expr := .letE (.var 0) (.var 0)
private def aliasArms : List (Pattern × Expr) :=
  [(.wildcard,usedAlias),(.wildcard,.lit (.int 7))]
def topDefaultWithAlias : Expr := .caseE (.lit .unit) aliasArms

/-- At the preceding implementation pin this independently typed
source was rejected. Only the top-level default-case retry was absent. -/
theorem topDefaultWithAlias_typed : Typing withInt topDefaultWithAlias .int := by
  let ctx : List Binding := withInt.locals.map Binding.signature
  have outer : LocalTyping [] ctx (.var 0) (.int : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance (.int : AnnotationTy (Fin 0))))
  have term : LocalTyping [] ctx usedAlias (.int : MonoTy) :=
    LocalTyping.letMono outer (LocalTyping.var rfl BindingTyping.mono)
  apply ClosedCase.localTypingWithCover withInt _ (.lit .unit) .unit .int aliasArms (by simp [aliasArms])
  · exact Or.inl ⟨(.wildcard,usedAlias),List.mem_cons_self,rfl⟩
  · exact LocalTyping.lit
  · exact ArmsTyping.cons (locals := []) rfl term
      (ArmsTyping.cons (locals := []) rfl (LocalTyping.lit (value := .int 7)) ArmsTyping.nil)

theorem topDefaultWithAlias_returns :
    ∃ scheme, Impl.infer withInt topDefaultWithAlias = .ok scheme := by
  exact Impl.complete_infer _ _ _ topDefaultWithAlias_typed

theorem topDefaultWithAlias_principal :
    ∃ scheme, Impl.infer withInt topDefaultWithAlias = .ok scheme ∧
      ∀ t, Typing withInt topDefaultWithAlias t → ∃ u, scheme.Instance u ∧ Subtype u t := by
  obtain ⟨scheme,hit⟩ := topDefaultWithAlias_returns
  exact ⟨scheme,hit,ApplyPrincipal.returned_is_principal _ _ _ hit⟩

#print axioms topDefaultWithAlias_typed
#print axioms topDefaultWithAlias_returns
#print axioms topDefaultWithAlias_principal

end Yulang.Goal.RemainingC709
