import Goal.ChecksC706

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.RemainingC706

open ChecksC706

def valueWithBounds : Expr := .letE LexicalWitness.selfApplication (.var 0)
def finiteSelfType : MonoTy := .arrow (.inter .int (.arrow .int .bool)) .bool

/-- Reopening a value with genuinely nonempty bounds is still missing from
the current entry. This witness is about this implementation, not the
existence of a total correct implementation of the frozen specification. -/
theorem value_with_bounds_gap :
    Typing emptyEnv valueWithBounds finiteSelfType ∧
      Impl.infer emptyEnv valueWithBounds = .error .untypable := by
  have returned : Impl.infer emptyEnv LexicalWitness.selfApplication = .ok LexicalWitness.selfScheme :=
    ChecksC705.self_application_at_entry.1
  have source := (Impl.implemented_returns_are_sound _ _ _ returned).2 _
    LexicalWitness.self_application_has_finite_instance
  constructor
  · exact LocalTyping.letValue rfl source
      (LocalTyping.var rfl (BindingTyping.poly source))
  · unfold valueWithBounds
    rw [Impl.infer_value_let _ _ _ rfl,returned]
    rfl

def oneTag : EnumDecl := ⟨[[]]⟩
def enumEnv : Env := ⟨[],[oneTag]⟩
def tagCase : Expr := .caseE (.ctor 0 0) [(.ctor 0 0 0,.lit .unit)]

/-- Even a valid exhaustive one-constructor match is outside the two
executable default-arm cases added here. -/
theorem exhaustive_tag_case_gap :
    Typing enumEnv tagCase .unit ∧ Impl.infer enumEnv tagCase = .error .untypable := by
  constructor
  · unfold tagCase
    apply LocalTyping.caseE (input := .nominal 0)
    · exact LocalTyping.ctor (decl := oneTag) (args := []) rfl rfl
    · simp
    · refine Or.inr ⟨0,oneTag,rfl,rfl,?_⟩
      intro tag smaller
      have bound : tag < 1 := smaller
      have zero : tag = 0 := by omega
      subst tag
      exact ⟨(.ctor 0 0 0,.lit .unit),List.mem_cons_self,rfl⟩
    · exact ArmsTyping.cons (locals := []) ⟨rfl,oneTag,[],rfl,rfl,rfl,rfl⟩
        (LocalTyping.lit (value := .unit)) ArmsTyping.nil
  · unfold tagCase
    rw [Impl.infer.eq_1]
    rfl

end Yulang.Goal.RemainingC706

