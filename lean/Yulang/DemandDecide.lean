import Yulang.DemandInterface
import Yulang.DemandDagMethod
import Yulang.DemandScope

/-!
# Open compilation and closed search with separated symbolic constraints

The branch budget belongs to each attempted translation. It is separate
from the let comparison policy and from the candidates for residual holes.
-/
namespace Yulang.Demand.Symbolic

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M

variable (s : Op → Signature (model d K) K) (mode : Policy) (limit : Limits)
  (e : Expr Op K (Fin d)) (c : Comp (model d K))

def plan : Plan C := compileWith s mode (Interface.Dag.method s mode limit) e [] c

theorem plan_iff (Γ : List (Binding M Op K (Fin d))) :
    Plan.Holds (BindingLookup M V s Γ) (plan s mode limit e c) ↔
      Plan.Holds (BindingLookup M V s Γ) (compile s mode e [] c) := by
  have matchesEmpty : Matches [] Γ := by intro i a h; simp at h
  exact (compileWith_exact s mode _ e [] Γ matchesEmpty c).trans
    (compile_exact s mode e [] Γ matchesEmpty c).symm

theorem plan_exact :
    Plan.Holds emptyEnv (plan s mode limit e c) ↔ Typing M V s [] e c := by
  have empty : emptyEnv = BindingLookup M V s [] := by
    funext n a
    simp [emptyEnv, BindingLookup]
  rw [empty, plan_iff, ← empty, closed_iff]

def resolve (pool : List C) : Answer C := (plan s mode limit e c).solve pool

theorem resolve_exact (pool : List C) :
    (resolve s mode limit e c pool).holds ↔ Typing M V s [] e c :=
  (Plan.solve_exact ..).trans (plan_exact ..)

theorem resolve_complete :
    Typing M V s [] e c ↔
    ∃ xs : List C, ∀ pool, xs ⊆ pool → resolve s mode limit e c pool = .yes := by
  constructor
  · intro typed
    obtain ⟨xs, ok⟩ := Plan.finite_support _ ((plan_exact s mode limit e c).mpr typed)
    exact ⟨xs, fun pool sub => (Plan.solve_yes ..).mpr (ok pool sub)⟩
  · rintro ⟨xs, ok⟩
    apply (resolve_exact s mode limit e c xs).mp
    rw [ok xs (fun _ h => h)]
    trivial

theorem resolve_resume {xs ys : List C} (grow : xs ⊆ ys) :
    (resolve s mode limit e c xs).resume ys = resolve s mode limit e c ys :=
  Answer.resume_solve grow _

private def finish : Answer C → Answer C
  | .pending p =>
    if inScope 0 e then Answer.sweep (propose s e c []) (.pending p) else .no
  | settled => settled

def automatic : Answer C :=
  let first := resolve s mode limit e c [c]
  finish s e c (Answer.sweep [(.top, []), (.bottom, [])] first)

private theorem finish_exact (a : Answer C) (basic : a.holds ↔ Typing M V s [] e c) :
    (finish s e c a).holds ↔ Typing M V s [] e c := by
  cases a with
  | pending p =>
    rw [finish]
    split
    · exact (Answer.sweep_exact ..).trans basic
    · rename_i missing
      exact ⟨False.elim, fun typed => missing (scope_required typed)⟩
  | _ => exact basic

theorem automatic_exact :
    (automatic s mode limit e c).holds ↔ Typing M V s [] e c :=
  finish_exact s e c _ ((Answer.sweep_exact ..).trans (resolve_exact s mode limit e c [c]))

theorem automatic_decided {b : Bool} (h : (automatic s mode limit e c).decided = some b) :
    Typing M V s [] e c ↔ b = true := by
  rw [← automatic_exact s mode limit e c]
  cases a : automatic s mode limit e c <;>
    simp [a, Answer.decided] at h <;> subst b <;> simp [Answer.holds]

end Yulang.Demand.Symbolic
