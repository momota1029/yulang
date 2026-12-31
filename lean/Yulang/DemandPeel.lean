import Yulang.DemandForm

/-!
# Instantiating a lambda block from a known arrow spine

Keep the full domain computation at each arrow, and the full codomain
at the final step. Producing any intermediate lambda is pure, so the
corresponding effect allowance imposes no further condition. A missing
arrow head leaves the general inference problem open.
-/
namespace Yulang.Demand.Interface

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d n : Nat} {K Op : Type}
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M

/-- Descend through the outermost arrow first. On return its parameter
goes at the end of the vector, after all its inner binders. -/
private def peelVector : (n : Nat) → C → Option (Vector C n × C)
  | 0, c => some (⟨#[], rfl⟩, c)
  | k+1, (.arrow a r b u, _) =>
    (peelVector k (b,u)).map fun (args, result) => (args.push (a,r), result)
  | _+1, _ => none

/-- Slot lookup uses one vector access, independently of the depth. -/
def peel (n : Nat) (c : C) : Option ((Fin n → C) × C) :=
  (peelVector n c).map fun (args, result) => (fun i => args[i.val], result)

private theorem peelVector_all {P Q : C → Prop}
    (step : ∀ a r b u s, Q (.arrow a r b u, s) → P (a,r) ∧ Q (b,u))
    {args : Vector C n} {c t : C} (h : Q c) (hit : peelVector n c = some (args,t)) :
    (∀ i : Fin n, P args[i.val]) ∧ Q t := by
  induction n generalizing c with
  | zero =>
    cases hit
    exact ⟨fun i => Fin.elim0 i, h⟩
  | succ k ih =>
    obtain ⟨type, row⟩ := c
    cases type <;> simp only [peelVector] at hit <;> try contradiction
    obtain ⟨⟨inner, result⟩, rest, eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    obtain ⟨first, tail⟩ := step _ _ _ _ _ h
    obtain ⟨previous, final⟩ := ih tail rest
    refine ⟨fun i => ?_, final⟩
    rw [Vector.getElem_push]
    split
    · rename_i hi
      exact previous ⟨i.val, hi⟩
    · exact first

/-- Propagate a domain condition and a residual demand through the direct
arrow path, preserving the de Bruijn order of the inputs. -/
theorem peel_all {P Q : C → Prop}
    (step : ∀ a r b u s, Q (.arrow a r b u, s) → P (a,r) ∧ Q (b,u))
    {v : Fin n → C} {c t : C} (h : Q c) (hit : peel n c = some (v,t)) :
    (∀ i, P (v i)) ∧ Q t := by
  obtain ⟨⟨args, result⟩, found, eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  exact peelVector_all step h found

variable [DecidableEq K] {s : Op → Signature (model d K) K}
  {Γ : List (Binding (model d K) Op K (Fin d))}
  {body : Expr Op K (Fin d)} {c t : Comp (model d K)}

private theorem vector_iff {args : Vector C n} (hit : peelVector n c = some (args,t)) :
    Typing M V s Γ (Spine.lams n body) c ↔
      Typing M V s (args.toList.map Binding.mono ++ Γ) body t := by
  induction n generalizing Γ c with
  | zero =>
    simp only [peelVector, Option.some.injEq, Prod.mk.injEq] at hit
    obtain ⟨rfl, rfl⟩ := hit
    rfl
  | succ k ih =>
    obtain ⟨type, row⟩ := c
    cases type <;> simp only [peelVector] at hit <;> try contradiction
    rename_i a r b u
    obtain ⟨⟨inner, result⟩, rest, eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    rw [Spine.lams, Vector.toList_push, List.map_append, List.append_assoc]
    have step : Typing M V s Γ (.lam (Spine.lams k body)) (.arrow a r b u, row) ↔
        Typing M V s (.mono (a,r) :: Γ) (Spine.lams k body) (b,u) := by
      apply direct_lam (a := (a,r)) (b := (b,u))
      intro p q le typed
      rw [← infer_exact] at typed ⊢
      exact narrow_close le typed
    exact step.trans (ih rest)

theorem peel_iff {v : Fin n → C} (hit : peel n c = some (v,t)) :
    Typing M V s Γ (Spine.lams n body) c ↔
      Typing M V s (((List.ofFn v).map Binding.mono) ++ Γ) body t := by
  obtain ⟨⟨args, result⟩, found, eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  rw [← Vector.toList_ofFn, Vector.ofFn_getElem]
  exact vector_iff found

end Yulang.Demand.Interface
