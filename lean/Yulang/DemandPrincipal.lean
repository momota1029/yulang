import Yulang.DemandWiden
import Yulang.StructuralDecisions

/-!
# Eliminating an application witness by an argument bound

A successful synthesis gives the least computation whenever the expression
is typable. It need not be typable, so the residual check at the synthesized
computation is essential, for example for the guard of a conditional.
-/
namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "A" => RowInference.signedAlgebra d K
local notation "C" => Comp M

/-- A partial, environment-independent synthesis. Unsupported expressions
retain the full application choice. -/
def principal (s : Op → Signature M K) : Expr Op K (Fin d) → Option C
  | .lit b => some (.base b, [])
  | .emptyRecord => some (.emptyRecord, [])
  | .pair x y => do
    let a ← principal s x
    let b ← principal s y
    some (.pair a.1 b.1, (M).join a.2 b.2)
  | .variant l x => do
    let a ← principal s x
    some (.variant l a.1, a.2)
  | .branch g y n => do
    let p ← principal s g
    let a ← principal s y
    let b ← principal s n
    some (.union a.1 b.1, (M).join p.2 ((M).join a.2 b.2))
  | .request op x => do
    let a ← principal s x
    some ((s op).output, (A).join a.2
      ((A).join ((A).head (s op).key) (RowInference.keysRow A (s op).extra)))
  | .boundary b x => do
    let a ← principal s x
    some (a.1, b.row A a.2)
  | _ => none

private theorem boundary_mono (b : RowInference.Boundary K (Fin d)) {x y : Directed.Row d K}
    (h : RowLe x y) : RowLe (b.row A x) (b.row A y) := by
  cases b <;> intro t ht <;>
    obtain ⟨u, mem, rfl⟩ := List.mem_map.mp ht <;>
    exact List.mem_map_of_mem (h u mem)

variable {s : Op → Signature (model d K) K} {x f : Expr Op K (Fin d)}
  {a : Comp (model d K)}

private theorem principal_lower (h : principal s x = some a)
    (Γ : List (Binding M Op K (Fin d))) (c : C) (ok : Typing M V s Γ x c) :
    Typing M V s Γ x a ∧ Comp.le M a c := by
  induction x generalizing a c with
  | lit =>
    simp only [principal, Option.some.injEq] at h
    subst a
    exact ⟨.lit ⟨.refl _, row_refl _⟩, (Typing.lit_iff ..).mp ok⟩
  | emptyRecord =>
    simp only [principal, Option.some.injEq] at h
    subst a
    exact ⟨.emptyRecord ⟨.refl _, row_refl _⟩, (Typing.emptyRecord_iff ..).mp ok⟩
  | pair x y ix iy =>
    simp only [principal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨p, hp, q, hq, rfl⟩ := h
    obtain ⟨u, v, hx, hy, sub⟩ := pair_iff.mp ok
    obtain ⟨tx, lx, rx⟩ := ix hp _ hx
    obtain ⟨ty, ly, ry⟩ := iy hq _ hy
    exact ⟨.pair tx ty ⟨.refl _, row_refl _⟩, .trans (.pair lx ly) sub, row_join_least rx ry⟩
  | variant l x ix =>
    simp only [principal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨u, hx, sub⟩ := variant_iff.mp ok
    obtain ⟨tx, lx, rx⟩ := ix hp _ hx
    exact ⟨.variant tx ⟨.refl _, row_refl _⟩, .trans (.variant lx) sub, rx⟩
  | branch g y n ig iy ino =>
    simp only [principal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨r, hr, p, hp, q, hq, rfl⟩ := h
    obtain ⟨hg, hy, hn⟩ := branch_iff.mp ok
    obtain ⟨tg, lg, rg⟩ := ig hr _ hg
    obtain ⟨ty, ly, ry⟩ := iy hp _ hy
    obtain ⟨tn, ln, rn⟩ := ino hq _ hn
    exact ⟨.branch (eg := r.2) (widen tg ⟨lg, row_refl _⟩) ty tn ⟨.refl _, row_refl _⟩,
      .unionElim ly ln, row_join_least rg (row_join_least ry rn)⟩
  | request op x ix =>
    simp only [principal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨hx, out, row⟩ := request_iff.mp ok
    obtain ⟨tx, lx, rx⟩ := ix hp _ hx
    exact ⟨.request (er := p.2) (widen tx ⟨lx, row_refl _⟩) (.refl _) (row_refl _),
      out, row_join_least rx row⟩
  | boundary b x ix =>
    simp only [principal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨input, hx, out, row⟩ := (Typing.boundary_iff ..).mp ok
    obtain ⟨tx, lx, rx⟩ := ix hp _ hx
    exact ⟨.boundary tx (.refl _) (row_refl _), .trans lx out,
      fun o ho => row o (boundary_mono b rx o ho)⟩
  | _ => simp [principal] at h

theorem principal_exact (h : principal s x = some a) (Γ : List (Binding M Op K (Fin d)))
    (c : C) : Typing M V s Γ x c ↔ Typing M V s Γ x a ∧ Comp.le M a c :=
  ⟨principal_lower h Γ c, fun ht => widen ht.1 ht.2⟩

theorem app_principal {Γ : List (Binding M Op K (Fin d))} {c : C}
    (h : principal s x = some a) : Typing M V s Γ (.app f x) c ↔
    Typing M V s Γ f (Comp.arrow M a c, c.2) ∧ Typing M V s Γ x a := by
  rw [app_iff]
  constructor
  · rintro ⟨b, hf, hx⟩
    obtain ⟨tx, sub, row⟩ := (principal_exact h Γ b).mp hx
    exact ⟨widen hf ⟨.arrow sub row (.refl _) (row_refl _), row_refl _⟩, tx⟩
  · exact fun ok => ⟨a, ok⟩

end Yulang.Demand
