import Yulang.DemandCompile
import Yulang.DemandProbes

/-!
# Open compilation and closed resolution

The choice of a finite pool is operational. Acceptance or rejection
settles the original unbounded judgment. A suspended result carries the
rest of exactly that judgment and can be resumed with different pools.
-/

namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M

variable (s : Op → Signature (model d K) K) (mode : Policy)
  (e : Expr Op K (Fin d)) (c : Comp (model d K))

theorem compiled_iff (Γ : List (Binding M Op K (Fin d))) :
    Plan.Holds (BindingLookup M V s Γ) (compile s mode e [] c) ↔
      Sat (BindingLookup M V s Γ) ((synthesize s e).query c) :=
  (compile_exact s mode e [] Γ (by intro i a h; simp at h) c).trans (synthesize_exact ..).symm

theorem closed_iff :
    Plan.Holds emptyEnv (compile s mode e [] c) ↔ Typing M V s [] e c := by
  have empty : emptyEnv = BindingLookup M V s [] := by
    funext n a
    simp [emptyEnv, BindingLookup]
  rw [empty]
  exact compile_exact s mode e [] [] (by intro i a h; simp at h) c

def resolve (pool : List C) : Answer C := (compile s mode e [] c).solve pool

theorem resolve_exact (pool : List C) :
    (resolve s mode e c pool).holds ↔ Typing M V s [] e c :=
  (Plan.solve_exact ..).trans (closed_iff ..)

theorem decided_exact (pool : List C) {b : Bool}
    (answer : (resolve s mode e c pool).decided = some b) :
    Typing M V s [] e c ↔ b = true := by
  rw [← resolve_exact s mode e c pool]
  cases h : resolve s mode e c pool <;>
    simp [h, Answer.decided] at answer <;> subst b <;> simp [Answer.holds]

/-- No fixed finite pool is postulated. Every typable closed instance
has a finite support which can be extended arbitrarily. -/
theorem resolve_complete :
    Typing M V s [] e c ↔ ∃ xs : List C, ∀ pool, xs ⊆ pool → resolve s mode e c pool = .yes := by
  constructor
  · intro typed
    obtain ⟨xs, ok⟩ := Plan.finite_support _ ((closed_iff s mode e c).mpr typed)
    exact ⟨xs, fun pool sub => (Plan.solve_yes ..).mpr (ok pool sub)⟩
  · rintro ⟨xs, ok⟩
    apply (resolve_exact s mode e c xs).mp
    rw [ok xs (fun _ h => h)]
    trivial

theorem resolve_resume {xs ys : List C} (grow : xs ⊆ ys) :
    (resolve s mode e c xs).resume ys = resolve s mode e c ys :=
  Answer.resume_solve grow _

/-- Try one result-directed computation per unrestricted hole at a time.
The simple probes avoid raising the pool size to the nesting depth.
A failure of all probes is still inconclusive. -/
def automatic : Answer C :=
  let first := resolve s mode e c [c]
  let pure := first.resume [(.top, [])]
  let basic := pure.resume [(.bottom, [])]
  basic.ifPending fun _ => propose s e c []

theorem automatic_exact :
    (automatic s mode e c).holds ↔ Typing M V s [] e c := by
  dsimp only [automatic]
  erw [Answer.ifPending_exact, Answer.resume_exact, Answer.resume_exact, resolve_exact]

theorem automatic_decided {b : Bool} (answer : (automatic s mode e c).decided = some b) :
    Typing M V s [] e c ↔ b = true := by
  rw [← automatic_exact s mode e c]
  cases h : automatic s mode e c <;>
    simp [h, Answer.decided] at answer <;> subst b <;> simp [Answer.holds]

end Yulang.Demand
