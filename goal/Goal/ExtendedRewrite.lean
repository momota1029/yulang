import Goal.ScopeRewrite
import Goal.InlineScopes

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ExtendedRewrite

inductive Plan (arity : Nat) (source : Expr) : Expr → Prop where
  | original {target : Expr} : ScopeRewrite.Plan arity source target → Plan arity source target
  | copied {target : Expr} :
      ScopeRewrite.Plan arity (InlineGuard.under arity source) target → Plan arity source target
  | compacted {target : Expr} : LiteralProjection.sourceOpportunity source = true →
      ScopeRewrite.Plan arity (InlineGuard.underCompact arity source) target → Plan arity source target

private def rawCopy (execute : Expr → Option Scheme) (arity : Nat) (source : Expr) : Option Scheme :=
  ExprEquality.runChanged (ScopeRewrite.tryPlan execute arity) source (InlineGuard.under arity source)

private def compactCopy (execute : Expr → Option Scheme) (arity : Nat) (source : Expr) : Option Scheme :=
  if LiteralProjection.sourceOpportunity source then
    ExprEquality.runChanged (ScopeRewrite.tryPlan execute arity) source (InlineGuard.underCompact arity source)
  else none

private def copyPhase (execute : Expr → Option Scheme) (arity : Nat) (source : Expr) : Option Scheme :=
  match compactCopy execute arity source with
  | some out => some out
  | none => rawCopy execute arity source

def run (execute : Expr → Option Scheme) (arity : Nat) (source : Expr) : Option Scheme :=
  match ScopeRewrite.tryPlan execute arity source with
  | some found => some found
  | none => copyPhase execute arity source

def runWithFirst (execute : Expr → Option Scheme) (arity : Nat) (source : Expr)
    (first : Option Scheme) : Option Scheme :=
  match ScopeRewrite.tryPlanWithFirst execute arity source first with
  | some found => some found
  | none => copyPhase execute arity source

theorem runWithFirst_eq (execute : Expr → Option Scheme) (arity : Nat) (source : Expr) :
    runWithFirst execute arity source (execute source) = run execute arity source := by
  simp only [runWithFirst,ScopeRewrite.tryPlanWithFirst_eq,run]

theorem retains {execute : Expr → Option Scheme} {arity : Nat} {source : Expr} {result : Scheme}
    (known : execute source = some result) : run execute arity source = some result := by
  simp [run,ScopeRewrite.retains_source_success execute arity source result known]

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
      cases compact : compactCopy execute arity source with
      | none =>
        obtain ⟨out,found⟩ := ScopeRewrite.success_of_plan planned ready
        exact ⟨out,by simpa only [run,earlier,copyPhase,compact,rawCopy] using ExprEquality.possible earlier found⟩
      | some prior => exact ⟨prior,by simp [run,earlier,copyPhase,compact]⟩
    | some old => exact ⟨old,by simp [run,earlier]⟩
  | compacted enabled planned =>
    cases earlier : ScopeRewrite.tryPlan execute arity source with
    | none =>
      obtain ⟨out,found⟩ := ScopeRewrite.success_of_plan planned ready
      have compact : compactCopy execute arity source = some out := by
        simpa only [compactCopy,enabled,ite_true] using ExprEquality.possible earlier found
      exact ⟨out,by simp [run,earlier,copyPhase,compact]⟩
    | some old => exact ⟨old,by simp [run,earlier]⟩

theorem copied_success {execute : Expr → Option Scheme} {arity : Nat} {source : Expr} {result : Scheme}
    (known : execute (InlineGuard.under arity source) = some result) :
    ∃ chosen, run execute arity source = some chosen :=
  success_of_plan (.copied .keep) known

theorem shape (execute : Expr → Option Scheme) (arity : Nat) (source : Expr) (result : Scheme)
    (found : run execute arity source = some result) :
    ∃ target, Plan arity source target ∧ execute target = some result := by
  unfold run at found
  cases original : ScopeRewrite.tryPlan execute arity source with
  | none =>
    cases compact : compactCopy execute arity source with
    | none =>
      have returned : rawCopy execute arity source = some result := by simpa [original,copyPhase,compact] using found
      obtain ⟨target,planned,got⟩ := ScopeRewrite.shape execute arity (InlineGuard.under arity source)
        result (ExprEquality.returned returned)
      exact ⟨target,.copied planned,got⟩
    | some old =>
      have says : old = result := by simpa [original,copyPhase,compact] using found
      subst old
      unfold compactCopy at compact
      split at compact
      · rename_i enabled
        obtain ⟨target,planned,got⟩ := ScopeRewrite.shape execute arity (InlineGuard.underCompact arity source)
          result (ExprEquality.returned compact)
        exact ⟨target,.compacted enabled planned,got⟩
      · contradiction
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
  | compacted _ lowered =>
    exact (InlineGuard.underCompact_iff source enums ctx live t).trans
      (ScopeRewrite.readback enums ctx live lowered t)


/-- The previous behavior, for comparison at the same lexical executor.
This is not a second public inference procedure. -/
private def originalRun (execute : Expr → Option Scheme) (arity : Nat) (source : Expr) : Option Scheme :=
  match ScopeRewrite.tryPlan execute arity source with
  | some found => some found
  | none => rawCopy execute arity source

theorem run_eq_original_without_opportunity (execute : Expr → Option Scheme) (arity : Nat)
    (source : Expr) (none : LiteralProjection.sourceOpportunity source = false) :
    run execute arity source = originalRun execute arity source := by
  simp [run,originalRun,copyPhase,compactCopy,none]

/-- A checked lexical result before the optimization is still a witness
to successful execution at this boundary. The earlier plan retains its
exact result; across the copy phase, success does not assert identity of
the chosen scheme or general acceptance by an incomplete caller. -/
theorem run_preserves_original_success (execute : Expr → Option Scheme) (arity : Nat)
    (source : Expr) (old : Scheme) (known : originalRun execute arity source = some old) :
    ∃ actual, run execute arity source = some actual := by
  unfold originalRun at known
  cases first : ScopeRewrite.tryPlan execute arity source with
  | some hit => exact ⟨hit,by simp [run,first]⟩
  | none =>
    have copied : rawCopy execute arity source = some old := by
      simpa only [first] using known
    have found := ExprEquality.returned copied
    obtain ⟨target,typed,success⟩ := ScopeRewrite.shape execute arity (InlineGuard.under arity source)
      old found
    exact success_of_plan (.copied typed) success

end Yulang.Goal.ExtendedRewrite
