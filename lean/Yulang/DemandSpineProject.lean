import Yulang.DemandSpineGoals
import Yulang.DemandIndependent

/-!
# Generating a constraint circuit for an entire lambda prefix

Reification threads one allowance through the uses and all body checks.
A failed check of eligibility or an unexpanded plan leaves the original
judgment to the enclosing compiler.
-/
namespace Yulang.Demand.Spine

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d n : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M
local notation "B" => Bound (Fin n) C

private def lower (ctx : Locals C) (check : C → Plan C) :
    Goal n C → Nat → Option (Circuit B × Nat)
  | .inl (i, c), budget => some (.atom (.lo i c), budget)
  | .inr c, budget => Plan.reifyMany n ctx (check c) budget

def constraints (s : Op → Signature M K) (mode : Policy) (ctx : Locals C)
    (n : Nat) (body : Expr Op K (Fin d)) (uses : Plan C) (budget : Nat) :
    Option (Circuit (Bound (Fin n) C) × Nat) :=
  if directedMany n ctx body then do
    let (p, left) ← Plan.reify ctx uses budget
    let q := p.subst (describe n (Nat.le_refl n))
    if q.eval Sum.isLeft then none
    else q.expand (lower ctx (compile s mode body (List.replicate n none ++ ctx))) left
  else none

variable {s : Op → Signature (model d K) K} {Γ : List (Binding (model d K) Op K (Fin d))}
  {ctx : Locals (Comp (model d K))} {body : Expr Op K (Fin d)}
  {mode : Policy} {uses : Plan (Comp (model d K))} {budget rest : Nat}
  {p : Circuit (Bound (Fin n) (Comp (model d K)))}

omit [DecidableEq K] in
private theorem matchesMany (h : Matches ctx Γ) (v : Fin n → C) :
    Matches (List.replicate n none ++ ctx) (((List.ofFn v).map Binding.mono) ++ Γ) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, List.ofFn_succ, List.map_cons, List.cons_append]
    exact (ih fun i => v i.succ).any _

private theorem lower_iff (h : Matches ctx Γ) (v : Fin n → C) (a : Goal n C)
    (r : lower ctx (compile s mode body (List.replicate n none ++ ctx)) a budget =
      some (p, rest)) :
    p.Holds (Bound.Holds v) ↔
      Tests v (Typing M V s (((List.ofFn v).map Binding.mono) ++ Γ) body) a := by
  rcases a with ⟨i,c⟩ | c
  · cases r; rfl
  · exact (Plan.reifyMany_iff h r v).trans (compile_exact _ _ _ _ _ (matchesMany h v) _)

theorem constraints_iff (h : Matches ctx Γ)
    (r : constraints s mode ctx n body uses budget = some (p, rest)) :
    p.Feasible (.isolated (Fin n)) ↔ Shared s Γ (lams n body) uses := by
  unfold constraints at r
  split at r <;> try contradiction
  rename_i ok
  obtain ⟨⟨q, left⟩, reified, projected⟩ := Option.bind_eq_some_iff.mp r
  dsimp only at projected
  split at projected <;> try contradiction
  rename_i strict
  rw [shared_iff, Circuit.Feasible]
  refine exists_congr fun v => ?_
  have flow : (Flow.isolated (Fin n)).Respects v := by
    intro i j eq
    have : i = j := of_decide_eq_true eq
    subst j
    exact ⟨.refl _, row_refl _⟩
  rw [and_iff_right flow, Circuit.expand_iff _ _ (fun a _ _ _ ha => lower_iff h v a ha) projected,
    tests_iff h ok v _ (Bool.eq_false_iff.mpr strict)]
  exact exists_congr fun b => and_congr_right fun _ => goals_iff h reified v b

theorem constraints_budget
    (r : constraints s mode ctx n body uses budget = some (p, rest)) : rest ≤ budget := by
  unfold constraints at r
  split at r <;> try contradiction
  obtain ⟨⟨q, left⟩, reified, projected⟩ := Option.bind_eq_some_iff.mp r
  dsimp only at projected
  split at projected <;> try contradiction
  refine Nat.le_trans (Circuit.expand_budget ?_ projected) ?_
  · rintro (⟨i, c⟩ | c) k u j hit
    · cases hit; exact Nat.le_refl _
    · have := Plan.reifyMany_budget hit
      omega
  · have := Plan.reify_budget reified
    omega

end Yulang.Demand.Spine
