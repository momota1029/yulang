import Fresh.EffectCorrelation
import Fresh.EffectState

/-! Compile uses of an arm's argument. A downstream payload requirement
    checks every producer. A resume checks every possible caller. -/
namespace Fresh.Effect
open Interval
open Named (Value Term eval)

inductive Use where
  | accept (t : Term)
  | resume (t : Term)
  | forward
  | store (center : Nat)

namespace Use

def Valid (v : Center.Declarations) (ρ : Substitution) (a : Parameter) : Use → Prop
  | .accept t => ∀ x, a.Receives v ρ x → Center.Le v x (eval ρ t)
  | .resume t => a.Resumes v ρ (eval ρ t)
  | .forward => a.Forward v ρ
  | .store b => a.Stores b v ρ

def generate (a : Parameter) : Use → Center.System
  | .accept t => a.lower.map fun x => .le x t
  | .resume t => a.upper.map fun x => .le t x
  | .forward => a.forwarding
  | .store b => [.within b a.lower a.upper]

theorem generate_exact (a d v ρ) :
    Center.Satisfies v (generate a d) ρ ↔ Valid v ρ a d := by
  cases d with
  | accept t =>
    rw [Valid,Parameter.receive_upper]
    simp only [Center.Satisfies,generate,List.forall_mem_map,Center.Meaning]
  | resume =>
    simp only [Center.Satisfies,generate,List.forall_mem_map,Center.Meaning,Valid,Parameter.Resumes]
  | forward => exact a.forward_exact _ _
  | store b =>
    simp only [generate,Valid,Center.Satisfies,List.forall_mem_singleton,Center.Meaning,
      Parameter.stores_exact]

end Use

/-- An arm's body supplies the uses of each parameter slot. -/
abbrev Contracts := ArmInput → List (Nat × Use)

namespace Contracts

def generate (sig : Signature) (uses : Contracts) (arms : List ArmInput) : Center.System :=
  arms.flatMap fun a => (uses a).flatMap fun d => d.2.generate (a.parameter sig d.1)

def Fits (sig : Signature) (uses : Contracts) (arms : List ArmInput) (v ρ) :=
  ∀ a ∈ arms, ∀ d ∈ uses a, d.2.Valid v ρ (a.parameter sig d.1)

theorem exact_constraints (sig uses arms v ρ) :
    Center.Satisfies v (generate sig uses arms) ρ ↔ Fits sig uses arms v ρ := by
  simp only [generate,Fits,← Use.generate_exact,Center.Satisfies,List.forall_mem_flatMap]

def solve (sig uses arms v base) := Center.solve v (base ++ generate sig uses arms)

theorem solve_sound {sig uses arms v base ρ} (h : solve sig uses arms v base = some ρ) :
    Center.Satisfies v base ρ ∧ Fits sig uses arms v ρ := by
  have ok := Center.solve_sound h
  rw [← exact_constraints]
  simpa only [Center.Satisfies,List.forall_mem_append] using ok

theorem solve_exact (sig uses arms v base) :
    (∃ ρ, solve sig uses arms v base = some ρ) ↔
      ∃ ρ, Center.Satisfies v base ρ ∧ Fits sig uses arms v ρ := by
  simp only [solve,Center.solve_exact,← exact_constraints,Center.Satisfies,List.forall_mem_append]

end Contracts
end Fresh.Effect
