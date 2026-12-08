import Goal.FloatComputedScopes
import Goal.ExprEquality

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ScopeRewrite

open AliasScope AliasVariables

inductive Plan (arity : Nat) (source : Expr) : Expr → Prop where
  | keep : Plan arity source source
  | aliases {target : Expr} : normalize arity source = some target → Plan arity source target
  | float : Plan arity source (FloatComputedArgument.under arity source)
  | aliasesAfterFloat {target : Expr} :
      normalize arity (FloatComputedArgument.under arity source) = some target → Plan arity source target

private def tryAliases (run : Expr → Option Scheme) (arity : Nat) (source : Expr) : Option Scheme :=
  match run source with
  | some s => some s
  | none => (normalize arity source).bind (ExprEquality.runChanged run source)

def tryPlan (run : Expr → Option Scheme) (arity : Nat) (source : Expr) : Option Scheme :=
  match tryAliases run arity source with
  | some s => some s
  | none => ExprEquality.runChanged (tryAliases run arity) source (FloatComputedArgument.under arity source)

theorem retains_source_success (run : Expr → Option Scheme) (arity : Nat) (source : Expr)
    (scheme : Scheme) (known : run source = some scheme) :
    tryPlan run arity source = some scheme := by
  simp [tryPlan,tryAliases,known]

private theorem alias_shape (run : Expr → Option Scheme) (arity : Nat) (source : Expr)
    (result : Scheme) (got : tryAliases run arity source = some result) :
    run source = some result ∨
      ∃ target, normalize arity source = some target ∧ run target = some result := by
  unfold tryAliases at got
  cases first : run source with
  | some s => simp_all
  | none =>
    cases norm : normalize arity source with
    | none => simp [first,norm] at got
    | some target =>
      have checked : ExprEquality.runChanged run source target = some result := by simpa [first,norm] using got
      exact .inr ⟨target,rfl,ExprEquality.returned checked⟩

theorem shape (run : Expr → Option Scheme) (arity : Nat) (source : Expr) (result : Scheme)
    (found : tryPlan run arity source = some result) :
    ∃ target, Plan arity source target ∧ run target = some result := by
  unfold tryPlan at found
  cases first : tryAliases run arity source with
  | some s =>
    simp [first] at found
    subst s
    rcases alias_shape _ _ _ _ first with old | ⟨target,normalized,got⟩
    · exact ⟨source,.keep,old⟩
    · exact ⟨target,.aliases normalized,got⟩
  | none =>
    have changed : ExprEquality.runChanged (tryAliases run arity) source
        (FloatComputedArgument.under arity source) = some result := by simpa [first] using found
    have retry := ExprEquality.returned changed
    rcases alias_shape _ _ _ _ retry with old | ⟨target,normalized,got⟩
    · exact ⟨_,.float,old⟩
    · exact ⟨target,.aliasesAfterFloat normalized,got⟩

theorem readback (enums : List EnumDecl) (ctx : List Binding) (live : AllLive enums ctx)
    {source target : Expr} (plan : Plan ctx.length source target)
    {p : Polarity} (t : Ty Empty p) :
    LocalTyping enums ctx source t ↔ LocalTyping enums ctx target t := by
  cases plan with
  | keep => exact Iff.rfl
  | aliases changed => exact typing_iff enums ctx live _ _ changed t
  | float => exact FloatComputedArgument.under_iff source enums ctx live t
  | aliasesAfterFloat changed =>
    exact (FloatComputedArgument.under_iff source enums ctx live t).trans
      (typing_iff enums ctx live _ _ changed t)

end Yulang.Goal.ScopeRewrite
