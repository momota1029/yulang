import Goal.LiteralLet

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ScopeEquiv

/-- Changing saved RHS code preserves any body judgment when the old and
new RHS agree on all producer and demand types in their saved scope.
The transport also reaches nested value lets and pattern arms. -/
theorem retarget_poly {enums : List EnumDecl} {ctx : List Binding} {before after body : Expr}
    (same : ∀ p (u : Ty Empty p), LocalTyping enums ctx before u ↔ LocalTyping enums ctx after u)
    {p : Polarity} (t : Ty Empty p) :
    LocalTyping enums (.poly before ctx::ctx) body t ↔
      LocalTyping enums (.poly after ctx::ctx) body t := by
  constructor <;> intro original
  · apply LiteralLet.transport original (.cons (.direct ?_) (LiteralLet.sameContext _ _))
    intro mode u scope i found old
    cases old with
    | poly prior => exact LocalTyping.var found (BindingTyping.poly ((same mode u).mp prior))
  · apply LiteralLet.transport original (.cons (.direct ?_) (LiteralLet.sameContext _ _))
    intro mode u scope i found old
    cases old with
    | poly prior => exact LocalTyping.var found (BindingTyping.poly ((same mode u).mpr prior))

end Yulang.Goal.ScopeEquiv
