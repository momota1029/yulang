import Yulang.DemandSymbolicScale
import Yulang.DemandProbeCost
import Yulang.DemandFactors

/-!
# The same rejected judgment in the two executable algorithms

For a shared identity at this family of targets, all delayed leaves of
the previous plan really are visited. This is stronger than counting
the size of a hypothetical full distribution.
-/

namespace Yulang.Demand.SymbolicScale

open Inference (Comp)
open SignedStructural

private def terminal (p : Plan C) := p = .no ∨ p = .done []

private theorem visits {p : Plan C} {n : Nat} (h : Plan.Alternatives terminal n p)
    (bad : ¬ p.Holds emptyEnv) : p.survey = (.no, n) := by
  induction h with
  | one leaf =>
    rcases leaf with rfl | rfl
    · rfl
    · exact False.elim (bad (by simp [Covers]))
  | fork _ _ left right =>
    rw [Plan.fork_iff] at bad
    rw [Plan.survey, left (fun ok => bad (.inl ok)), right (fun ok => bad (.inr ok))]
    rfl

private theorem paths (n : Nat) : ArrowCount (target first last n) (2^(n+1)) := by
  induction n with
  | zero => exact .union .arrow .arrow
  | succ n ih =>
    rw [target, Nat.pow_succ, Nat.mul_comm]
    exact .inter (.union .arrow .arrow) ih

private theorem atArrow (a b : C) :
    terminal (Plan.under a (compile sig .full (.var 0) [some a] b)) := by
  change terminal ((Plan.done [(0, b)]).restrict (checkComp a))
  rw [Plan.restrict]
  split
  · exact .inr rfl
  · exact .inl rfl

private theorem prior_shape (n : Nat) :
    Plan.Alternatives terminal (2^(n+1))
      (compile sig .full idFn [] (target first last n, [])) := by
  unfold idFn compile
  rw [compileWith]
  simp only [Method.consult, Method.skip]
  apply (paths n).alternatives
  rintro ⟨a,b⟩
  exact atArrow a b

theorem prior (n : Nat) :
    (compile sig .full idFn [] (target first last (n+1), [])).survey = (.no, 2^(n+2)) := by
  refine visits (prior_shape (n+1)) ?_
  rw [closed_iff]
  exact rejected n

theorem probe_bound (n : Nat) :
    (Symbolic.survey (problem (n+1))).1 = some false ∧
    (Symbolic.survey (problem (n+1))).2 ≤ 16 * (n+2) := by
  have bound := Symbolic.survey_exact (problem (n+1))
  rw [(size (n+1)).2] at bound
  exact ⟨bound.1.trans (refute n), by omega⟩

theorem symbolic (n : Nat) :
    Symbolic.plan sig .full ⟨0, some 0⟩ idFn (target first last (n+1), []) = .no := by
  unfold Symbolic.plan idFn
  rw [compileWith]
  unfold Method.consult
  have h : (Interface.Dag.method sig .full ⟨0, some 0⟩).tryShared idFn []
      (.require 0 (target first last (n+1), [])) = some false := by
    change Spine.tryBody sig .full ⟨0, some 0⟩ (.var 0) [] (need (target first last (n+1))) = _
    have eq := compiled (n+1)
    unfold check at eq
    simp [Spine.tryBody, eq, Spine.one, refute]
  unfold idFn at h
  rw [h]
  rfl

end Yulang.Demand.SymbolicScale
