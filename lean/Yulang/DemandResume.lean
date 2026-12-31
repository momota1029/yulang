import Yulang.DemandSolve

/-!
# Reusing solved factors

An arbitrary change of the finite pool preserves the residual's unbounded
meaning. On a growing pool the *observable result of finite search* also
agrees with starting over. The latter is stronger than soundness.
-/

namespace Yulang.Demand

variable {C : Type}

theorem Plan.trial_mono {xs ys : List C} (grow : xs ⊆ ys) (p : Plan C) :
    p.trial xs = true → p.trial ys = true := by
  induction p with
  | no | done => exact id
  | joint p q ip iq =>
    simp only [trial, Bool.and_eq_true]
    exact fun h => ⟨ip h.1, iq h.2⟩
  | fork f ih =>
    simp only [trial, Bool.or_eq_true]
    exact Or.imp (ih true) (ih false)
  | need f ih =>
    simp only [trial, List.any_eq_true]
    exact fun ⟨a, mem, ha⟩ => ⟨a, grow mem, ih a ha⟩

namespace Answer

def resume (pool : List C) : Answer C → Answer C
  | .yes => .yes
  | .no => .no
  | .pending p => p.solve pool

theorem resume_exact (pool : List C) (a : Answer C) :
    (a.resume pool).holds ↔ a.holds := by
  cases a with
  | pending p => exact Plan.solve_exact pool p
  | _ => rfl

theorem resume_joint (pool : List C) (a : Answer C) (b : Unit → Answer C) :
    (a.joint b).resume pool = (a.resume pool).joint (fun _ => (b ()).resume pool) := by
  cases a with
  | yes | no => rfl
  | pending p =>
    cases h : b () <;> simp [joint, resume, h, Plan.solve] <;>
      cases p.solve pool <;> rfl

theorem resume_either (pool : List C) (a : Answer C) (b : Unit → Answer C) :
    (a.either b).resume pool = (a.resume pool).either (fun _ => (b ()).resume pool) := by
  cases a with
  | yes | no => rfl
  | pending p =>
    cases h : b () <;> simp [either, resume, h, Plan.solve] <;>
      cases p.solve pool <;> rfl

/-- Exact equality includes both kinds of decision and the suspended plan. -/
theorem resume_solve {xs ys : List C} (grow : xs ⊆ ys) (p : Plan C) :
    (p.solve xs).resume ys = p.solve ys := by
  induction p with
  | no => rfl
  | done t => cases t <;> rfl
  | joint p q ip iq => rw [Plan.solve, resume_joint, ip, iq, Plan.solve]
  | fork f ih => rw [Plan.solve, resume_either, ih, ih, Plan.solve]
  | need f =>
    rw [Plan.solve]
    split
    · rename_i ok
      rw [Plan.solve, ite_eq_left (Plan.trial_mono grow _ ok)]
      rfl
    · rfl

end Answer
end Yulang.Demand
