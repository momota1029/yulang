import Yulang.DemandRealization

/-!
# Principal open requirements of a successful path

Compare computations only at the same de Bruijn index. This is a normal
form up to order and mutual subtyping for the observations available to
the declarative binding judgment. It does not identify distinct paths.
-/

namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M

def entails (x y : Nat × C) : Bool := decide (x.1 = y.1) && checkComp x.2 y.2

theorem entails_spec (x y : Nat × C) :
    entails x y = true ↔ x.1 = y.1 ∧ Comp.le M x.2 y.2 := by
  rw [entails, Bool.and_eq_true, decide_eq_true_eq, checkComp_iff]

private theorem entails_refl (x : Nat × C) : entails x x = true :=
  (entails_spec ..).mpr ⟨rfl, .refl _, row_refl _⟩

private theorem entails_trans {x y z : Nat × C} (xy : entails x y = true)
    (yz : entails y z = true) : entails x z = true := by
  obtain ⟨i, ty, row⟩ := (entails_spec ..).mp xy
  obtain ⟨j, ty', row'⟩ := (entails_spec ..).mp yz
  exact (entails_spec ..).mpr ⟨i.trans j, .trans ty ty', fun o h => row' o (row o h)⟩

def reduceTrace (t : Trace C) := DemandFront.prune entails t

variable (s : Op → Signature (model d K) K)

theorem reduce_exact (Γ : List (Binding M Op K (Fin d))) (t : Trace C) :
    Covers (BindingLookup M V s Γ) (reduceTrace t) ↔ Covers (BindingLookup M V s Γ) t := by
  apply DemandFront.all_iff entails entails_refl entails_trans t
    (fun z => BindingLookup M V s Γ z.1 z.2)
  intro x y h le
  obtain ⟨eq, ty⟩ := (entails_spec ..).mp le
  rw [← eq]
  exact (Typing.var_iff ..).mp (widen ((Typing.var_iff ..).mpr h) ty)

private theorem compare_all (t u : Trace C)
    (imp : ∀ Γ, Covers (BindingLookup M V s Γ) t → Covers (BindingLookup M V s Γ) u)
    (R : Nat × C → Prop) (up : ∀ {x y}, R x → entails x y = true → R y)
    (ht : ∀ x ∈ t, R x) : ∀ y ∈ u, R y := by
  obtain ⟨Γ, eq⟩ := realize s t
  have ct : Covers (BindingLookup M V s Γ) t :=
    fun z hz => (eq _ _).mpr ⟨z.2, hz, .refl _, row_refl _⟩
  intro y hy
  obtain ⟨a, ha, le⟩ := (eq _ _).mp (imp Γ ct y hy)
  exact up (ht (y.1, a) ha) ((entails_spec ..).mpr ⟨rfl, le⟩)

theorem reduce_minimal (t u : Trace C)
    (same : ∀ Γ, Covers (BindingLookup M V s Γ) t ↔ Covers (BindingLookup M V s Γ) u) :
    (reduceTrace t).length ≤ u.length := by
  apply DemandFront.minimal entails entails_refl entails_trans
  exact fun R up => ⟨compare_all s _ _ (fun Γ => (same Γ).mpr) R up,
    compare_all s _ _ (fun Γ => (same Γ).mp) R up⟩

def summary (e : Expr Op K (Fin d)) (c : C) : Query C :=
  (infer s e c).bind fun t => .ok (reduceTrace t)

theorem summary_exact (Γ : List (Binding M Op K (Fin d))) (e : Expr Op K (Fin d)) (c : C) :
    Sat (BindingLookup M V s Γ) (summary s e c) ↔ Typing M V s Γ e c := by
  rw [← infer_exact, Sat, summary, Search.accept_bind]
  simp only [Search.accept, reduce_exact]
  rfl

/-- Determinate answers require no guessed types. A suspended query is
left unresolved, including cases where both alternatives may later fail. -/
def verdict (q : Query C) : Option Bool :=
  match q with
  | .ok t => some t.isEmpty
  | .fail => some false
  | .step _ => none

theorem verdict_exact (e : Expr Op K (Fin d)) (c : C) {b : Bool}
    (done : verdict (infer s e c) = some b) :
    Typing M V s [] e c ↔ b = true := by
  rw [← infer_exact, Sat]
  cases h : infer s e c with
  | fail => simp [h, verdict] at done; simp [Search.accept, ← done]
  | ok t =>
    cases t with
    | nil => simp [h, verdict] at done; simp [Covers, Search.accept, done]
    | cons z zs =>
      simp [h, verdict] at done
      subst b
      refine ⟨fun ct => ?_, by simp⟩
      have no := (show Covers _ (z :: zs) from ct) z (.head _)
      simp [BindingLookup] at no
  | step => simp [h, verdict] at done

end Yulang.Demand
