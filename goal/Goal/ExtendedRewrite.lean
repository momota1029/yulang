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
  | none => ExprEquality.runChanged (ScopeRewrite.tryPlan execute arity) source (InlineGuard.under arity source)

def runWithFirst (execute : Expr → Option Scheme) (arity : Nat) (source : Expr)
    (first : Option Scheme) : Option Scheme :=
  match ScopeRewrite.tryPlanWithFirst execute arity source first with
  | some found => some found
  | none => ExprEquality.runChanged (ScopeRewrite.tryPlan execute arity) source (InlineGuard.under arity source)

theorem runWithFirst_eq (execute : Expr → Option Scheme) (arity : Nat) (source : Expr) :
    runWithFirst execute arity source (execute source) = run execute arity source := by
  simp only [runWithFirst,ScopeRewrite.tryPlanWithFirst_eq,run]

theorem retains {execute : Expr → Option Scheme} {arity : Nat} {source : Expr} {result : Scheme}
    (known : execute source = some result) : run execute arity source = some result := by
  simp [run,ScopeRewrite.retains_source_success execute arity source result known]

theorem copied_success {execute : Expr → Option Scheme} {arity : Nat} {source : Expr} {result : Scheme}
    (known : execute (InlineGuard.under arity source) = some result) :
    ∃ chosen, run execute arity source = some chosen := by
  cases first : ScopeRewrite.tryPlan execute arity source with
  | none =>
    have prefers := ScopeRewrite.retains_source_success execute arity _ result known
    exact ⟨result,by simpa only [run,first] using ExprEquality.possible first prefers⟩
  | some old => exact ⟨old,by simp [run,first]⟩

theorem success_of_plan {execute : Expr → Option Scheme} {arity : Nat} {source target : Expr}
    {result : Scheme} (plan : Plan arity source target) (ready : execute target = some result) :
    ∃ actual, run execute arity source = some actual := by
  cases plan with
  | original old =>
    obtain ⟨out,hit⟩ := ScopeRewrite.success_of_plan old ready
    exact ⟨out,by simp [run,hit]⟩
  | copied planned =>
    cases earlier : ScopeRewrite.tryPlan execute arity source with
    | none =>
      obtain ⟨out,found⟩ := ScopeRewrite.success_of_plan planned ready
      exact ⟨out,by simpa only [run,earlier] using ExprEquality.possible earlier found⟩
    | some old => exact ⟨old,by simp [run,earlier]⟩

theorem shape (execute : Expr → Option Scheme) (arity : Nat) (source : Expr) (result : Scheme)
    (found : run execute arity source = some result) :
    ∃ target, Plan arity source target ∧ execute target = some result := by
  unfold run at found
  cases original : ScopeRewrite.tryPlan execute arity source with
  | none =>
    have accepted : ExprEquality.runChanged (ScopeRewrite.tryPlan execute arity) source
        (InlineGuard.under arity source) = some result := by simpa [original] using found
    obtain ⟨t,changed,got⟩ := ScopeRewrite.shape execute arity (InlineGuard.under arity source)
      result (ExprEquality.returned accepted)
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
