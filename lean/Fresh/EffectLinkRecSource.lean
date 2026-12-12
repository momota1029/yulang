import Fresh.EffectLinkRecCheck

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
open Yulang Fresh.Interval

open Scc
namespace Definitions
variable (ds : Definitions)

/-- Derivation height counts crossings between components. Calls
    within one component all consult the same assignment. -/
def At (ds : Definitions) (plan : Scc.Plan) : Nat → Scc.Context
  | 0 => fun _ _ _ => False
  | n+1 => fun i ρ t => i ∈ ds.names ∧ ∃ σ : Named.Env,
      (∀ k ∈ ds.captured, σ k = ρ k) ∧ ds.Checks plan i (ds.At plan n) σ ∧
      t = .arr (Named.eval σ (ds.param i).ty) (σ i)

def Instance (plan : Scc.Plan) : Scc.Context := fun i ρ t => ∃ n, ds.At plan n i ρ t

def Valid (plan : Scc.Plan) (ρ : Named.Env) :=
  ∀ i ∈ ds.names, ∃ t, ds.Instance plan i ρ t

def Accepts (plan : Scc.Plan) (ρ : Named.Env) (i : Nat) (sig : Signature) :=
  ∃ t, ds.Instance plan i ρ t ∧ Center.Le variance t (Named.eval ρ sig.ty)

variable {plan : Scc.Plan}

theorem at_exact (res : Online.Resolves ds.group [] ds.group.dots plan) (n : Nat) :
    (ds.group.program plan).At n = ds.At plan n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i ρ t
    apply propext
    simp only [Scc.Program.At,At,ds.checks_exact res,ih]
    rfl

theorem instance_eq (res : Online.Resolves ds.group [] ds.group.dots plan) :
    (ds.group.program plan).Instance = ds.Instance plan := by
  funext i ρ t
  exact propext (exists_congr fun n => by rw [ds.at_exact res])

theorem valid_exact (res : Online.Resolves ds.group [] ds.group.dots plan) (ρ) :
    (ds.group.program plan).Valid ρ ↔ ds.Valid plan ρ := by
  have closed : (ds.group.program plan).Closed :=
    fun _ mem => res.closed _ ((res.calls _).mpr mem)
  rw [Scc.Program.Valid,and_iff_right closed,ds.instance_eq res]
  rfl

theorem accepts_eq (res : Online.Resolves ds.group [] ds.group.dots plan) (ρ) :
    Admits (ds.group.program plan) ρ = ds.Accepts plan ρ := by
  funext i sig
  rw [Admits,ds.instance_eq res]
  rfl

end Definitions

namespace Module
variable (e : Module) {S : Type}

/-- Body typing is independent of the candidate lists, the interval
    solver, the evaluator and its depth. Resolution uses the existing
    delayed-receiver judgment for all dots of the source group. -/
def Typed (ρ : Named.Env) (z : Ref e.block.size) (n : Nat)
    (m : Graph 0 S) (v : Ref e.block.size → S) (row : List Nat) :=
  Declarations (Poly.frozen e.captured) m v e.fns (first (fresh e.block.count)) ∧
    ∃ plan, Online.Resolves e.defs.group [] e.defs.group.dots plan ∧ e.defs.Valid plan ρ ∧
      e.body.Judges (e.defs.Accepts plan ρ) (Poly.frozen e.captured) (token e.block.count)
        m v row (Poly.initial e.captured) (last (fresh e.block.count)) ⟨z,n⟩

theorem typed_exact (ρ z n) (m : Graph 0 S) (v row) :
    e.block.Typing ρ z n m v row ↔ e.Typed ρ z n m v row := by
  rw [Block.Typing,Typed]
  apply and_congr_right
  intro _
  apply exists_congr
  intro plan
  apply and_congr_right
  intro res
  rw [← e.defs.valid_exact res,← e.defs.accepts_eq res]
  rfl

theorem rejected :
    e.infer = [] ↔ ¬ ∃ (ρ : Named.Env) (T : Type) (m : Graph 0 T) (v : Ref e.block.size → T),
      ∃ z n row, e.Typed ρ z n m v row := by
  simp only [failed,Block.HasSolution,typed_exact]

theorem source_principal (ρ n) (tg : Graph 0 S) (target : Layer 0 S) (row) :
    (∃ r ∈ e.infer, r.Offers ρ ∧ r.report.remaining = n ∧
      r.report.answer.types.Instance Structural.rowLe tg target ∧ r.report.row ⊆ row) ↔
    ∃ (T : Type) (m : Graph 0 T) (v : Ref e.block.size → T) (embed : S → T) (z : Ref e.block.size),
      (∀ i, (tg i).map embed = m (embed i)) ∧ e.Typed ρ z n m v row ∧
      RegularValueTypes.Subtype m Structural.rowLe (m (v z)) (target.map embed) := by
  simp only [principal,Block.Instance,typed_exact]

end Module

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
