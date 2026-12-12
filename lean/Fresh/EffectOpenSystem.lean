import Fresh.EffectOpenUse

/-! The structural upper bounds are kept apart from the nominal
    inequalities. An empty effect interval imposes no shared store. -/
namespace Fresh.Effect.Branch.Open
open Interval
variable {n : Nat}

def Test.limits : Test → List Limit
  | .closed d => Limit.infer d
  | _ => []

def Test.generate (names : Names) (θ : Values) : Test → Center.System
  | .impossible => [.le (.atom .int) (.atom .bool)]
  | .integer d => needs names θ d .integer
  | .boolean d => needs names θ d .boolean
  | .closed _ => []

theorem Test.constraints {names θ v ρ} (ok : Represents names θ v ρ) (t : Test) :
    (t.limits.all (Limit.accepts θ) = true ∧ Center.Satisfies v (t.generate names θ) ρ) ↔
    t.check θ = true := by
  cases t with
  | impossible =>
    simp [generate,Center.Satisfies,Center.Meaning,Center.Le,Named.eval,check]
  | closed => rw [limits,Limit.infer_exact]; simp [generate,Center.Satisfies,check]
  | integer => simp [limits,generate,needs_exact ok,check,Kind.check]
  | boolean => simp [limits,generate,needs_exact ok,check,Kind.check]

namespace Plan

def limits (p : Plan n) := p.tests.flatMap Test.limits
def generate (p : Plan n) (names θ) := p.tests.flatMap (Test.generate names θ)

theorem constraints {names θ v ρ} (ok : Represents names θ v ρ) (p : Plan n) :
    (p.limits.all (Limit.accepts θ) = true ∧ Center.Satisfies v (p.generate names θ) ρ) ↔
    p.tests.all (Test.check θ) = true := by
  simp only [limits,generate,List.all_eq_true,List.forall_mem_flatMap,
    Center.Satisfies,← Test.constraints ok]
  simp only [forall_and]

def system (p : Plan n) (names) (a : Assignment n) (base : Center.System) (ds) :=
  base ++ demands ds names a ++ p.generate names a.vals

def infer (p : Plan n) (names a base ds v) :=
  if p.limits.all (Limit.accepts a.vals) then Center.infer v (p.system names a base ds)
  else none

def Solution (p : Plan n) (names a base ds v ρ) :=
  p.limits.all (Limit.accepts a.vals) = true ∧
    Center.Satisfies v (p.system names a base ds) ρ

theorem meaning (p : Plan n) {names a base ds v ρ} (ok : Represents names a.vals v ρ) :
    p.Solution names a base ds v ρ ↔
      p.close a = some (p.out.read a) ∧ Center.Satisfies v base ρ ∧ Meets ds names a v ρ := by
  have splitSys : Center.Satisfies v (p.system names a base ds) ρ ↔
      (Center.Satisfies v base ρ ∧ Meets ds names a v ρ) ∧
        Center.Satisfies v (p.generate names a.vals) ρ := by
    simp only [system,← demands_exact,Center.Satisfies,List.forall_mem_append]
  rw [Solution,splitSys,← and_assoc,and_right_comm,and_assoc]
  simp only [close,ite_eq_left_iff,reduceCtorEq,imp_false,Decidable.not_not]
  rw [← p.constraints ok]
  exact ⟨fun ⟨l,g,b⟩ => ⟨⟨l,g⟩,b⟩,fun ⟨⟨l,g⟩,b⟩ => ⟨l,g,b⟩⟩

end Plan
end Fresh.Effect.Branch.Open
