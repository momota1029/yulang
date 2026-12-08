import Goal.ScopeRewrite
import Goal.InlineScopes

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ExtendedRewrite

inductive Plan (arity : Nat) (source : Expr) : Expr → Prop where
  | original {target : Expr} : ScopeRewrite.Plan arity source target → Plan arity source target
  | copied {target : Expr} :
      ScopeRewrite.Plan arity (InlineGuard.under arity source) target → Plan arity source target

def run (execute : Expr → Option Scheme) (arity : Nat) (source : Expr) : Option Scheme :=
  match ScopeRewrite.tryPlan execute arity source with
  | some found => some found
  | none => ScopeRewrite.tryPlan execute arity (InlineGuard.under arity source)

theorem retains {execute : Expr → Option Scheme} {arity : Nat} {source : Expr} {result : Scheme}
    (known : execute source = some result) : run execute arity source = some result := by
  simp [run,ScopeRewrite.retains_source_success execute arity source result known]

theorem copied_success {execute : Expr → Option Scheme} {arity : Nat} {source : Expr} {result : Scheme}
    (known : execute (InlineGuard.under arity source) = some result) :
    ∃ chosen, run execute arity source = some chosen := by
  cases first : ScopeRewrite.tryPlan execute arity source with
  | none => exact ⟨result,by
      simp [run,first,ScopeRewrite.retains_source_success execute arity _ result known]⟩
  | some old => exact ⟨old,by simp [run,first]⟩

theorem shape (execute : Expr → Option Scheme) (arity : Nat) (source : Expr) (result : Scheme)
    (found : run execute arity source = some result) :
    ∃ target, Plan arity source target ∧ execute target = some result := by
  unfold run at found
  cases original : ScopeRewrite.tryPlan execute arity source with
  | none =>
    obtain ⟨t,changed,got⟩ := ScopeRewrite.shape execute arity (InlineGuard.under arity source)
      result (by simpa [original] using found)
    exact ⟨t,.copied changed,got⟩
  | some old =>
    simp [original] at found
    subst old
    obtain ⟨t,changed,got⟩ := ScopeRewrite.shape execute arity source result original
    exact ⟨t,.original changed,got⟩

theorem readback (enums : List EnumDecl) (ctx : List Binding) (live : AliasVariables.AllLive enums ctx)
    {source target : Expr} (plan : Plan ctx.length source target)
    {p : Polarity} (t : Ty Empty p) :
    LocalTyping enums ctx source t ↔ LocalTyping enums ctx target t := by
  cases plan with
  | original old => exact ScopeRewrite.readback enums ctx live old t
  | copied lowered =>
    exact (InlineGuard.under_iff source enums ctx live t).trans
      (ScopeRewrite.readback enums ctx live lowered t)

end Yulang.Goal.ExtendedRewrite
