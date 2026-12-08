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

theorem all_default_multiarm_is_still_rejected : Impl.infer blank multiDefault = .error .untypable := by
  rw [Impl.infer.eq_1]
  rfl

/-- A regression witness for this implementation, not a refutation of
the existence of an implementation for the frozen main theorem. -/
theorem current_runtime_not_complete : ¬ Complete Impl.infer := by
  intro claim
  obtain ⟨out,real⟩ := claim blank _ _ still_missing_source_is_typed
  rw [all_default_multiarm_is_still_rejected] at real
  cases real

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

end Yulang.Goal.RemainingC709
