import Yulang.I144LetCompositionC690

/-! A compositional application rule with an explicit unresolved
obligation. The input computation requirement is contravariant on
both value type and evaluation row. The rule is quantified over an
arbitrary scope, ambient environment and rows. -/
namespace Yulang.I144.C690.ApplicationComposition
open CommonEffectRecursiveSource (Expr Typing Binding SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open LetComposition (Minimum)
open Yulang.I143.C679.LetEta (comp_refl)

def result (returns : Computation) (start : Common.Row) : Computation :=
  (returns.1,Common.rowJoin start returns.2)

theorem exact (S : List SemanticSignature) (Γ : List (Binding s))
    (f x : Expr s) (domain returns arg : Computation) (start : Common.Row)
    (callee : Minimum S Γ f (Comp.arrow Common.model domain returns,start))
    (argument : Minimum S Γ x arg) (out : Computation) :
    Typing S Γ (.app f x) out ↔
      Comp.le Common.model arg domain ∧ Comp.le Common.model (result returns start) out := by
  rw [Typing.app_iff]
  constructor
  · rintro ⟨A,B,F,p,q,bound⟩
    have funBound := (callee _).mp p
    have argBound := (argument _).mp q
    have shape := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp funBound.1
    refine ⟨⟨Common.subtype_trans argBound.1 shape.1,fun k h => shape.2.1 k (argBound.2 k h)⟩,?_⟩
    exact ⟨Common.subtype_trans shape.2.2.1 bound.1,fun k h => bound.2 k
      (h.elim (fun hb => Or.inl (funBound.2 k hb)) (fun hb => Or.inr (shape.2.2.2 k hb)))⟩
  · rintro ⟨applicability,above⟩
    exact ⟨domain,returns,start,(callee _).mpr (comp_refl _),(argument _).mpr applicability,above⟩

theorem no_silent_call (S : List SemanticSignature) (Γ : List (Binding s)) (f x : Expr s)
    (domain returns arg : Computation) (start : Common.Row)
    (callee : Minimum S Γ f (Comp.arrow Common.model domain returns,start))
    (argument : Minimum S Γ x arg) (notAdmitted : ¬ Comp.le Common.model arg domain) :
    ¬ ∃ out, Typing S Γ (.app f x) out := by
  rintro ⟨out,typed⟩
  exact notAdmitted ((exact S Γ f x domain returns arg start callee argument out).mp typed).1

theorem least_when_admitted (S : List SemanticSignature) (Γ : List (Binding s)) (f x : Expr s)
    (domain returns arg : Computation) (start : Common.Row)
    (callee : Minimum S Γ f (Comp.arrow Common.model domain returns,start))
    (argument : Minimum S Γ x arg) (admitted : Comp.le Common.model arg domain) :
    Minimum S Γ (.app f x) (result returns start) := fun out =>
  (exact S Γ f x domain returns arg start callee argument out).trans
    ⟨And.right,fun h => ⟨admitted,h⟩⟩

end Yulang.I144.C690.ApplicationComposition
