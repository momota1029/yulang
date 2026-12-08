import Goal.ChecksC706

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.RemainingC706

open ChecksC706

def valueWithBounds : Expr := .letE LexicalWitness.selfApplication (.var 0)
def finiteSelfType : MonoTy := .arrow (.inter .int (.arrow .int .bool)) .bool

/-- The old path through a plain signature cannot encode this source.
C707 preserves and freshens the boundary list at each use instead. -/
theorem value_with_bounds_gap : BoundlessLet.fromScheme LexicalWitness.selfScheme = none := rfl

def oneTag : EnumDecl := ⟨[[]]⟩
def enumEnv : Env := ⟨[],[oneTag]⟩
def tagCase : Expr := .caseE (.ctor 0 0) [(.ctor 0 0 0,.lit .unit)]

/-- The declarative witness from C706 is retained. C707 now also
takes this example through the executable enum branch. -/
theorem exhaustive_tag_case_well_typed : Typing enumEnv tagCase .unit := by
  unfold tagCase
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

end Yulang.Goal.RemainingC706

