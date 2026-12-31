import Yulang.DemandEliminate
import Yulang.DemandDirected
import Yulang.DemandSubstitute
import Yulang.DemandQuantify
import Yulang.DemandReify

/-!
# Projecting an unknown arrow to a circuit over its input

An arrow leaf (u, v) imposes u ≤ X and asks whether the body can
return v at X. The same X occurs at every leaf. This is exact when
possible body results at each X have common lower results in the
family. Reifying the body leaves upper bounds on X. No guessed
result row or list of arrow combinations is needed.
-/

namespace Yulang.Demand.Symbolic

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M
local notation "B" => Bound Unit C

def Fits (a b : C) (p : C × C) := Comp.le M p.1 a ∧ Comp.le M b p.2

def leaf (s : Op → Signature M K) (mode : Policy) (ctx : Locals C)
    (body : Expr Op K (Fin d)) (p : C × C) (budget : Nat) :
    Option (Circuit B × Nat) := do
  let (q, rest) ← Plan.reify ctx (compile s mode body (none :: ctx) p.2) budget
  return (.both (.atom (.lo () p.1)) (q.subst fun t => .atom (.hi () t)), rest)

/-- A circuit that accepts without a single arrow still needs the
lambda body to be typable. Leave this case to the ordinary judgment. -/
def project (s : Op → Signature M K) (mode : Policy) (ctx : Locals C)
    (body : Expr Op K (Fin d)) (q : Circuit (C × C)) (budget : Nat) :
    Option (Circuit B × Nat) :=
  if !q.eval (fun _ => false) then
    q.expand (leaf s mode ctx body) budget
  else none

variable {s : Op → Signature (model d K) K} {Γ : List (Binding (model d K) Op K (Fin d))}
  {ctx : Locals (Comp (model d K))} {mode : Policy} {body : Expr Op K (Fin d)}
  {q : Circuit (Comp (model d K) × Comp (model d K))} {p : Circuit (Bound Unit (Comp (model d K)))}
  {budget rest : Nat}

private theorem leaf_iff (h : Matches ctx Γ) (a : C) (x : C × C)
    (r : leaf s mode ctx body x budget = some (p, rest)) :
    p.Holds (Bound.Holds (fun _ => a)) ↔
      Comp.le M x.1 a ∧ ∃ b, Typing M V s (.mono a :: Γ) body b ∧ Comp.le M b x.2 := by
  simp only [leaf, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
    pure, Option.some.injEq, Prod.mk.injEq] at r
  obtain ⟨t, _, eq, rfl, rfl⟩ := r
  rw [Circuit.Holds, Circuit.Holds, Bound.Holds, Circuit.subst_iff _ _ _ (Comp.le M a)
    (fun _ => Iff.rfl), Plan.reify_iff h eq, compile_exact s mode _ _ _ (h.any (.mono a))]
  exact and_congr_right fun _ =>
    ⟨fun ok => ⟨_, ok, .refl _, row_refl _⟩, fun ⟨_, ok, le⟩ => widen ok le⟩

theorem project_iff (h : Matches ctx Γ) (ok : directedIn ctx body = true)
    (r : project s mode ctx body q budget = some (p, rest)) (a : C) :
    p.Holds (Bound.Holds (fun _ => a)) ↔
      ∃ b, Typing M V s (.mono a :: Γ) body b ∧ q.Holds (Fits a b) := by
  unfold project at r
  split at r
  · rename_i test
    have nontrivial : ¬ q.Holds (fun _ => False) := by
      intro sat
      have pos : q.eval (fun _ => false) = true := by simpa [Circuit.eval_iff] using sat
      simp [pos] at test
    have down := fun x y (hx : Typing M V s (.mono a :: Γ) body x)
        (hy : Typing M V s (.mono a :: Γ) body y) => directedIn_sound h ok hx hy
    exact (Circuit.expand_iff _ _ (fun x _ _ _ hx => leaf_iff h a x hx) r).trans
      (quantify_iff a _ down q nontrivial).symm
  · contradiction

theorem project_budget (r : project s mode ctx body q budget = some (p, rest)) : rest ≤ budget := by
  unfold project at r
  split at r
  · refine Circuit.expand_budget ?_ r
    intro x i b j eq
    simp only [leaf, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      pure, Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨_, _, reified, rfl, rfl⟩ := eq
    have := Plan.reify_budget reified
    omega
  · contradiction

end Yulang.Demand.Symbolic
