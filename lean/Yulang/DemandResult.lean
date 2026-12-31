import Yulang.DemandSummary

/-!
# A result and its residual obligation, or an indexed family

A bound has a meaning only together with its residual. Even when no
environment-independent bound is available, the family still describes
every result admitted by the open expression.
-/

namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)

inductive Result (C : Type) where
  | bounded (a : C) (residual : Query C)
  | family (atResult : C → Query C)

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M

def Result.query (r : Result C) (c : C) : Query C :=
  match r with
  | .bounded a q => both q (test (checkComp a c))
  | .family f => f c

variable (s : Op → Signature (model d K) K) (e : Expr Op K (Fin d))

def synthesize : Result C :=
  match principal s e with
  | some a => .bounded a (summary s e a)
  | none => .family (summary s e)

theorem synthesize_exact (Γ : List (Binding M Op K (Fin d))) (c : C) :
    Sat (BindingLookup M V s Γ) ((synthesize s e).query c) ↔ Typing M V s Γ e c := by
  unfold synthesize
  split
  · rename_i a h
    rw [Result.query, sat_both, sat_test, checkComp_iff, summary_exact, ← principal_exact h]
  · exact summary_exact ..

/-- A bounded summary has a unique least result up to mutual subtyping
in every environment solving the residual, and no results in any other. -/
theorem bounded_exact {a : C} {q : Query C} (h : synthesize s e = .bounded a q)
    (Γ : List (Binding M Op K (Fin d))) (c : C) :
    Typing M V s Γ e c ↔ Sat (BindingLookup M V s Γ) q ∧ Comp.le M a c := by
  rw [← synthesize_exact, h, Result.query, sat_both, sat_test, checkComp_iff]

/-- Agreement at the free result slot of the existing principal scheme. -/
theorem principal_scheme {α : Type} (sig : Signatures Op K α) (ctx : SchemeEnv K (Fin d) α)
    (Γ : List (Binding M Op K (Fin d))) (ρ : α → C)
    (henv : EnvRel M V s ρ ctx Γ) (hsig : SigRel M ρ sig s) (c : C) :
    (RecursiveEffects.principal sig ctx e).Holds M V (Inference.extend ρ c) ↔
      Sat (BindingLookup M V s Γ) ((synthesize s e).query c) :=
  (RecursiveEffects.principal_exact M V s e sig ctx Γ ρ henv hsig c).trans
    (synthesize_exact s e Γ c).symm

/-- Principality as a comparison between traces, without a context
quantifier on the right. Every sound open candidate has its successful
paths covered, at the same output, by paths of the synthesized result. -/
theorem principal_traces (candidate : C → Query C) :
    (∀ c Γ, Sat (BindingLookup M V s Γ) (candidate c) → Typing M V s Γ e c) ↔
    ∀ c t, (candidate c).accept (· = t) →
      ∃ u, ((synthesize s e).query c).accept (· = u) ∧
        ∀ z ∈ u, ∃ a, (z.1, a) ∈ t ∧ Comp.le M a z.2 := by
  simp only [← synthesize_exact s e]
  exact forall_congr' fun _ => context_iff s _ _

end Yulang.Demand
