import Goal.LiteralLet

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.DefaultCase

theorem wildcard {enums : List EnumDecl} {ctx : List Binding} {s b : Expr} {input out : MonoTy}
    (scrutinee : LocalTyping enums ctx s input) (body : LocalTyping enums ctx b out) :
    LocalTyping enums ctx (.caseE s [(.wildcard,b)]) out := by
  apply LocalTyping.caseE scrutinee (by simp)
  · exact Or.inl ⟨(.wildcard,b),List.mem_cons_self,rfl⟩
  · exact ArmsTyping.cons (locals := []) rfl body ArmsTyping.nil

theorem bind {enums : List EnumDecl} {ctx : List Binding} {s b : Expr} {input out : MonoTy}
    (scrutinee : LocalTyping enums ctx s input)
    (body : LocalTyping enums (.mono input::ctx) b out) :
    LocalTyping enums ctx (.caseE s [(.bind,b)]) out := by
  apply LocalTyping.caseE scrutinee (by simp)
  · exact Or.inl ⟨(.bind,b),List.mem_cons_self,rfl⟩
  · exact ArmsTyping.cons (locals := [input]) rfl body ArmsTyping.nil

theorem wildcard_body {enums : List EnumDecl} {ctx : List Binding} {b : Expr} {input out : MonoTy}
    (arms : ArmsTyping enums ctx input [(.wildcard,b)] out) :
    LocalTyping enums ctx b out := by
  cases arms with
  | cons selected check rest =>
    change _ = [] at selected
    subst_vars
    exact check

theorem bind_body {enums : List EnumDecl} {ctx : List Binding} {b : Expr} {input out : MonoTy}
    (arms : ArmsTyping enums ctx input [(.bind,b)] out) :
    LocalTyping enums (.mono input::ctx) b out := by
  cases arms with
  | cons selected check rest =>
    change _ = [input] at selected
    subst_vars
    exact check

theorem arms_subsume {enums : List EnumDecl} {ctx : List Binding} {input lower target : MonoTy}
    {arms : List (Pattern × Expr)} (typed : ArmsTyping enums ctx input arms lower)
    (below : Subtype lower target) : ArmsTyping enums ctx input arms target := by
  induction arms with
  | nil => exact ArmsTyping.nil
  | cons hd tl ih =>
    cases typed with
    | cons ready head tail => exact ArmsTyping.cons ready (LocalTyping.subsume head below) (ih tail)

end Yulang.Goal.DefaultCase
