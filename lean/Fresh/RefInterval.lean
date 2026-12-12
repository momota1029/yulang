import Fresh.RefField
import Fresh.EffectContracts

/-! Ordinary arrow subsumption at an annotated endomorphism argument.
    The argument belongs to the receiver. Only the latent effect row is
    instantiated separately on every projection of the run field. -/
namespace Fresh.Effect.Branch.Ref
open Interval
variable {n : Nat}

structure Call (n : Nat) where
  input : Named.Term
  output : Named.Term
  effects : Events n

def Call.accepts (c : Call n) (v : Center.Declarations) (ρ : Named.Env) (a : Named.Value) :=
  Center.Le v (.arr (Named.eval ρ c.input) (Named.eval ρ c.output)) (.arr a a)

def Call.parameter (c : Call n) : Parameter := ⟨[c.output],[c.input]⟩

theorem Call.interval (c : Call n) (v ρ b) :
    c.parameter.Stores b v ρ ↔ c.accepts v ρ (ρ b) := by
  rw [← Parameter.stores_exact]
  simp only [Center.Holds,parameter,List.forall_mem_singleton,accepts,Center.Le,and_comm]

def Call.project (c : Call n) (e : Events n) := e ++ c.effects

theorem Call.projection (c : Call n) (e) :
    (Open.Bound.mk e [0]).row (fun _ => c.effects.map fun o => ⟨o,[]⟩) = c.project e := by
  simp [Open.Bound.row,project,List.map_map,Function.comp_def]

def bounds (cs : List (Call n)) : Parameter :=
  ⟨cs.map Call.output,cs.map Call.input⟩

theorem bounds_exact (cs : List (Call n)) (v ρ b) :
    (bounds cs).Stores b v ρ ↔ ∀ c ∈ cs, c.accepts v ρ (ρ b) := by
  rw [← Parameter.stores_exact]
  simp only [bounds,Center.Holds,List.forall_mem_map,Call.accepts,Center.Le,forall_and,and_comm]

/-- Requirements from the initializer, the uses of the final result
    and every update. No comparison between reference types is needed. -/
def system (cs : List (Call n)) (b : Nat) (initial : Named.Term)
    (reads : List Named.Term) : Center.System :=
  [.within b (initial :: (bounds cs).lower) (reads ++ (bounds cs).upper)]

def Fits (cs : List (Call n)) (b : Nat) (initial : Named.Term)
    (reads : List Named.Term) (v : Center.Declarations) (ρ : Named.Env) :=
  Center.Le v (Named.eval ρ initial) (ρ b) ∧
  (∀ t ∈ reads, Center.Le v (ρ b) (Named.eval ρ t)) ∧
  ∀ c ∈ cs, c.accepts v ρ (ρ b)

theorem system_exact (cs : List (Call n)) (b initial reads v ρ) :
    Center.Satisfies v (system cs b initial reads) ρ ↔ Fits cs b initial reads v ρ := by
  simp only [system,Center.Satisfies,List.forall_mem_singleton,Center.Meaning,
    Fits,← bounds_exact,← Parameter.stores_exact,Center.Holds,List.forall_mem_cons,
    List.forall_mem_append,and_assoc]
  exact and_congr_right fun _ => and_left_comm

theorem principal (cs : List (Call n)) (b initial reads base v ρ) :
    (∃ out, Center.infer v (base ++ system cs b initial reads) = some out ∧
      Center.Admits v out ρ) ↔ Center.Satisfies v base ρ ∧ Fits cs b initial reads v ρ := by
  rw [Center.principal,← system_exact]
  simp only [Center.Satisfies,List.forall_mem_append]

theorem solve_exact (cs : List (Call n)) (b initial reads base v) :
    (∃ ρ, Center.solve v (base ++ system cs b initial reads) = some ρ) ↔
      ∃ ρ, Center.Satisfies v base ρ ∧ Fits cs b initial reads v ρ := by
  rw [Center.solve_exact]
  simp only [← system_exact,Center.Satisfies,List.forall_mem_append]

theorem edge_count (cs : List (Call n)) (reads : List Named.Term) :
    (bounds cs).lower.length + (reads ++ (bounds cs).upper).length + 1 =
      2 * cs.length + reads.length + 1 := by
  simp [bounds]
  omega

end Fresh.Effect.Branch.Ref
