import Yulang.I145PolarReadbackC697

/-! The positive row solver changes all still-open value/effect obligations
by the same substitution as the output. This matters for negative row
positions in a value constraint; no independence assumption about those
positions is smuggled into readback. -/
namespace Yulang.I145.C697.Rows

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C696.Readback (cleanCode)
open RowFlowSchemes (Problem Models)

inductive Test (α : Type) where
  | value (lo hi : TyTerm α)
  | effect (lo hi : RowTerm α)

def Test.subst (f : α → CompTerm β) : Test α → Test β
  | .value a b => .value (a.subst f) (b.subst f)
  | .effect a b => .effect (a.subst f) (b.subst f)

def Test.Holds (val : α → Computation) : Test α → Prop
  | .value a b => Common.Subtype (a.eval Common.model val) (b.eval Common.model val)
  | .effect a b => Common.rowLe (a.eval Common.model val) (b.eval Common.model val)

def checks (val : α → Computation) (ts : List (Test α)) : Prop := ∀ c ∈ ts, c.Holds val

theorem checks_subst (ts : List (Test α)) (f : α → CompTerm β) (v : β → Computation) :
    checks v (ts.map (Test.subst f)) ↔ checks (fun a => (f a).eval Common.model v) ts := by
  simp only [checks,List.forall_mem_map]
  exact forall_congr' (fun c => forall_congr' (fun _ => by
    cases c <;> simp [Test.Holds,Test.subst]))

theorem row_subst_assignment (scheme : RowFlowSchemes.Scheme n)
    (cap : Cap → Computation) (params : Fin n → Computation) :
    (fun x => (rowSubst scheme x).eval Common.model (Sum.elim cap params)) = pack cap params scheme := by
  funext i
  cases i with
  | inl c => rfl
  | inr j =>
    change ((params j).1,((convert (scheme j)).rename Sum.inr).eval Common.model (Sum.elim cap params)) =
      ((params j).1,RowFlowSchemes.instantiate algebra scheme (fun i => (params i).2) j)
    rw [RowTerm.eval_rename,convert_eval]
    rfl

structure Open (Cap : Type) (n : Nat) where
  code : CompTerm (Cap ⊕ Fin n)
  needs : List (Test (Cap ⊕ Fin n))

def discharge (problem : Problem n) (before : Open Cap n) : Option (Open Cap n) :=
  match RowFlowSchemes.solve problem with
  | .unsupported => none
  | .solved scheme =>
    some ⟨cleanCode (before.code.subst (rowSubst scheme)),before.needs.map (Test.subst (rowSubst scheme))⟩

def Allows (state : Open Cap n) (val : Cap ⊕ Fin n → Computation) (out : Computation) : Prop :=
  checks val state.needs ∧ Comp.le Common.model (state.code.eval Common.model val) out

theorem assigned_ledger (state : Open Cap n) (cap : Cap → Computation)
    (param : Fin n → Computation) (scheme : RowFlowSchemes.Scheme n) (out : Computation) :
    Allows ⟨cleanCode (state.code.subst (rowSubst scheme)),
      state.needs.map (Test.subst (rowSubst scheme))⟩ (Sum.elim cap param) out ↔
    Allows state (pack cap param scheme) out := by
  exact and_congr ((checks_subst _ _ _).trans (row_subst_assignment scheme cap param ▸ Iff.rfl))
    (eval_readback state.code cap param scheme ▸ Iff.rfl)

theorem discharge_mixed_exact (problem : Problem n) (before after : Open Cap n)
    (ran : discharge problem before = some after) (cap : Cap → Computation) (out : Computation) :
    (∃ v : Fin n → Computation, Models algebra problem (fun i => (v i).2) ∧
        Allows before (Sum.elim cap v) out) ↔
    (∃ p : Fin n → Computation, Allows after (Sum.elim cap p) out) := by
  unfold discharge at ran
  split at ran
  · cases ran
  · rename_i scheme solved
    obtain rfl := Option.some.inj ran.symm
    constructor
    · rintro ⟨v,found,all⟩
      obtain ⟨rp,asRows⟩ := (RowFlowSchemes.solve_models_exact algebra problem scheme solved _).mp found
      let p : Fin n → Computation := fun i => ((v i).1,rp i)
      have same : pack cap p scheme = Sum.elim cap v := by
        funext j
        cases j with
        | inl k => rfl
        | inr k => exact Prod.ext rfl (Common.rowLe_antisymm (asRows k).1 (asRows k).2)
      exact ⟨p,(assigned_ledger before cap p scheme out).mpr (same.symm ▸ all)⟩
    · rintro ⟨p,all⟩
      exact ⟨fun i => pack cap p scheme (.inr i),
        RowFlowSchemes.solve_instantiates_model algebra problem scheme solved _,
        (assigned_ledger before cap p scheme out).mp all⟩

end Yulang.I145.C697.Rows
