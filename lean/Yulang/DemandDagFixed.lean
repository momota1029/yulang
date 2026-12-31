import Yulang.DemandDagInputs
import Yulang.DemandDagEval

/-!
# Checking all output obligations at the least permitted inputs

When arrow decomposition leaves no choices of input, the conjunction of
lower bounds gives one least vector. Narrowing the parameter bindings
preserves any feasible body result. The least result under that vector
therefore witnesses all output obligations at once, even if their own
structural checks need disjunctions.
-/

namespace Yulang.Demand.Interface.Dag

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d k : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M
local notation "W" => Fin k → C
local notation "H" => Graph k d K

variable {s : Op → Signature (model d K) K} {Γ : List (Binding (model d K) Op K (Fin d))}
  {ctx : Locals (Comp (model d K))} {x : Expr Op K (Fin d)} {g : Graph k d K}
  {w : Fin k → Comp (model d K)} {b t : Comp (model d K)} {ans : Bool}
  {q : Circuit (Comp (model d K))}

private theorem narrowMany {u : W} (le : ∀ i, Comp.le M (w i) (u i)) {a : Query C}
    (sat : Sat (BindingLookup M V s (((List.ofFn u).map Binding.mono) ++ Γ)) a) :
    Sat (BindingLookup M V s (((List.ofFn w).map Binding.mono) ++ Γ)) a := by
  induction k generalizing a with
  | zero => simpa using sat
  | succ k ih =>
    simp only [List.ofFn_succ, List.map_cons, List.cons_append] at sat ⊢
    apply narrow_close (le 0)
    rw [← sat_close] at sat ⊢
    exact ih (fun i => le i.succ) sat

theorem collect_feasible {p : Circuit (Spine.Goal k C)} (picked : collect p = some (w,q)) :
    Feasible s Γ x p ↔
      ∃ b, Typing M V s (((List.ofFn w).map Binding.mono) ++ Γ) x b ∧ q.Holds (Comp.le M b) := by
  constructor
  · rintro ⟨u, b, typed, sat⟩
    obtain ⟨le, h⟩ := (collect_iff picked u b).mp sat
    refine ⟨b, ?_, h⟩
    rw [← infer_exact] at typed ⊢
    exact narrowMany le typed
  · rintro ⟨b, typed, h⟩
    exact ⟨w, b, typed, (collect_iff picked w b).mpr ⟨fun i => ⟨.refl _, row_refl _⟩, h⟩⟩

/-- Check the guard before constructing any output test. Answers about
the output stay private to this assignment, including negative answers. -/
def Graph.measure (g : H) (w : W) (q : Circuit C) : Option (Bool × Nat) :=
  if g.guard.eval (Test.check w) then
    evaluateFrom g.arena.lookup g.arena.size w (q.subst g.port.test) g.assumed
  else some (false, 0)

def Graph.fixed (g : H) (w : W) (q : Circuit C) : Option Bool :=
  (g.measure w q).map Prod.fst

/-- The graph compiler supplies the order premise of evaluateFrom_work_le.
The budget may include unused demands or duplicates. Only output expansions
are charged here. The guard was projected separately during packing. -/
theorem Represents.measure_le (ok : Represents s ctx x g) (B : List (Nat × Need d K))
    (cover : Requires (q.subst g.port.test) (fun i a => (i,a) ∈ B))
    (closed : ∀ i a, (i,a) ∈ B → ∀ p, g.arena.lookup i = some p →
      Requires (Need.project a p) (fun j y => (j,y) ∈ B))
    {n : Nat} (hit : g.measure w q = some (ans,n)) : n ≤ remaining B g.assumed := by
  unfold Graph.measure at hit
  split at hit
  · exact evaluateFrom_work_le B cover closed (fun i p h => (ok.earlier i p h).requires) hit
  · cases hit
    exact Nat.zero_le _

theorem Represents.fixed_iff (ok : Represents s ctx x g) (known : Matches ctx Γ)
    (hit : g.fixed w q = some ans) :
    ans = true ↔ ∃ b, Typing M V s (((List.ofFn w).map Binding.mono) ++ Γ) x b ∧
      q.Holds (Comp.le M b) := by
  obtain ⟨v, fits, eq⟩ := ok.valid.total w
  change inputs v = w at eq
  subst w
  have gate : g.guard.eval (Test.check (inputs v)) = true ↔
      g.guard.Holds (Test.Holds (inputs v)) := by
    rw [Circuit.eval_iff]
    exact ⟨g.guard.Holds_mono (fun x => (Test.check_iff _ x).mp),
      g.guard.Holds_mono (fun x => (Test.check_iff _ x).mpr)⟩
  obtain ⟨⟨b,n⟩, done, eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  unfold Graph.measure at done
  split at done
  · rename_i good
    have res := evaluateFrom_iff fits (ok.assumptions v fits (gate.mp good)) done
    rw [Circuit.subst_iff _ _ _ _ (Port.test_iff v g.port)] at res
    refine res.trans ⟨fun sat => ⟨_, (ok.body known fits _).mpr
      ⟨gate.mp good, .refl _, row_refl _⟩, sat⟩, ?_⟩
    rintro ⟨y, typed, sat⟩
    have le := ((ok.body known fits y).mp typed).2
    exact q.Holds_mono (fun _ h =>
      ⟨.trans le.1 h.1, fun o ho => h.2 o (le.2 o ho)⟩) sat
  · rename_i bad
    cases done
    exact iff_of_false Bool.false_ne_true fun ⟨b, typed, _⟩ =>
      bad (gate.mpr ((ok.body known fits b).mp typed).1)

theorem Represents.direct_iff (ok : Represents s ctx x g) (known : Matches ctx Γ)
    (hit : g.fixed w (.atom t) = some ans) :
    ans = true ↔ Typing M V s (((List.ofFn w).map Binding.mono) ++ Γ) x t :=
  (ok.fixed_iff known hit).trans
    ⟨fun ⟨_, typed, le⟩ => widen typed le, fun typed => ⟨t, typed, .refl _, row_refl _⟩⟩

end Yulang.Demand.Interface.Dag
