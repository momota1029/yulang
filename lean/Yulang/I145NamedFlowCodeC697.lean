import Yulang.I145RowMixedLedgerC697
import Yulang.CommonRowHeadSolver

/-! Read the existing exact raw-head flow solver back into named public row
terms. Required head provenance comes from actual declaration keys. Arbitrary
signed occurrences are never silently converted into raw named heads. -/
namespace Yulang.I145.C697.Heads

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Common (Row Occurrence rowEmpty rowJoin)
open CommonSignedRows
open Yulang.I145.C697.Rows (convert convert_eval)

structure Problem (n : Nat) where
  flow : RowFlowSchemes.FlatProblem n
  required : List (Fin n × Nat)

def encode (s key : Nat) : Occurrence := encodeOccurrence (Directed.raw (n := s) key)

def Problem.semantics (s : Nat) (p : Problem n) : CommonRowHeadFlow.Problem n :=
  ⟨p.flow,p.required.map (fun pair => (pair.1,encode s pair.2))⟩

def propagated (p : Problem n) (i : Fin n) : List Nat :=
  (p.required.filter (fun pair => decide (i ∈ RowFlowSchemes.reachable p.flow pair.1))).map Prod.snd

theorem head_names (s : Nat) (p : Problem n) (i : Fin n) :
    CommonRowHeadFlow.propagated (p.semantics s) i = (propagated p i).map (encode s) := by
  unfold CommonRowHeadFlow.propagated propagated Problem.semantics
  rw [List.filter_map]
  simp only [List.map_map,Function.comp_def]

def joins : List (RowTerm α) → RowTerm α
  | [] => .empty
  | r::rs => .join r (joins rs)

theorem joins_named (s : Nat) (γ : α → Computation) (keys : List Nat) :
    (joins (keys.map (fun k => (RowTerm.var (.operation k) : RowTerm (Named.Slot α))))).eval
      Common.model (Named.decode s γ) =
        fun p => p ∈ keys.map (encode s) := by
  induction keys with
  | nil =>
    funext p
    exact propext ⟨False.elim,fun no => by cases no⟩
  | cons a as ih =>
    funext p
    change (embedRow [Directed.raw (n := s) a] p ∨
      (joins (as.map (fun k => (RowTerm.var (.operation k) : RowTerm (Named.Slot α))))).eval
        Common.model (Named.decode s γ) p) = _
    have eq : (joins (as.map (fun k => (RowTerm.var (.operation k) : RowTerm (Named.Slot α))))).eval
        Common.model (Named.decode s γ) p = (p ∈ as.map (encode s)) := congrFun ih p
    rw [eq]
    apply propext
    simp only [List.map_cons,List.mem_cons]
    exact or_congr ⟨fun ⟨x,m,h⟩ => by
      obtain rfl := List.mem_singleton.mp m
      exact h.symm,
      fun h => ⟨_,List.mem_cons_self,h.symm⟩⟩ Iff.rfl

def rigid (p : Problem n) (j : Fin n) : RowTerm (Named.Slot (Cap ⊕ Fin n)) :=
  joins ((propagated p j).map (fun k => .var (.operation k)))

def propagatedSlot (p : Problem n) (j : Fin n) : RowTerm (Named.Slot (Cap ⊕ Fin n)) :=
  .join (rigid p j)
    ((convert (RowFlowSchemes.coalesce p.flow j)).rename (fun i => .parameter (.inr i)))

def substitution (p : Problem n) : Named.Slot (Cap ⊕ Fin n) → CompTerm (Named.Slot (Cap ⊕ Fin n))
  | .parameter (.inr j) => ⟨.var (.parameter (.inr j)),propagatedSlot p j⟩
  | key => .var key

def assignments (s : Nat) (p : Problem n) (cap : Cap → Computation)
    (free : Fin n → Computation) : Named.Slot (Cap ⊕ Fin n) → Computation :=
  Named.decode s (Sum.elim cap (fun i =>
    ((free i).1,(CommonRowHeadFlow.coalesce (p.semantics s)).instantiate (fun j => (free j).2) i)))

theorem trackedRows_exact (s : Nat) (p : Problem n) (cap : Cap → Computation)
    (free : Fin n → Computation) :
    (fun x => (substitution p x).eval Common.model (Named.decode s (Sum.elim cap free))) =
      assignments s p cap free := by
  funext x
  cases x with
  | operation _ => rfl
  | parameter x =>
    cases x with
    | inl _ => rfl
    | inr j =>
      let γ : Named.Slot (Cap ⊕ Fin n) → Computation := Named.decode s (Sum.elim cap free)
      change ((free j).1,(propagatedSlot p j).eval Common.model γ) =
        ((free j).1,(CommonRowHeadFlow.coalesce (p.semantics s)).instantiate (fun k => (free k).2) j)
      apply congrArg (Prod.mk (free j).1)
      change rowJoin ((rigid p j).eval Common.model γ)
        (((convert (RowFlowSchemes.coalesce p.flow j)).rename (fun i => .parameter (.inr i))).eval Common.model γ) =
        rowJoin (fun o => o ∈ CommonRowHeadFlow.propagated (p.semantics s) j)
          (RowFlowSchemes.instantiate Common.rowAlgebra (RowFlowSchemes.coalesce p.flow) (fun k => (free k).2) j)
      rw [head_names,RowTerm.eval_rename,convert_eval]
      exact congrArg (fun h : Row => rowJoin h _) (joins_named s (Sum.elim cap free) (propagated p j))

theorem checked_name_models (s : Nat) (p : Problem n) (cap : Cap → Computation)
    (free : Fin n → Computation) (checked : CommonRowHeadFlow.check (p.semantics s) = true) :
    CommonRowHeadFlow.Models (p.semantics s) (fun i => (assignments s p cap free (.parameter (.inr i))).2) :=
  CommonRowHeadFlow.coalesce_models _ checked _

theorem model_retraction (s : Nat) (p : Problem n) (cap : Cap → Computation)
    (free : Fin n → Computation) (valid : CommonRowHeadFlow.Models (p.semantics s) (fun i => (free i).2)) :
    assignments s p cap free = Named.decode s (Sum.elim cap free) := by
  have retraction := CommonRowHeadFlow.coalesce_retraction (p.semantics s) (fun i => (free i).2) valid
  funext i
  cases i with
  | operation d => rfl
  | parameter x =>
    cases x with
    | inl j => rfl
    | inr j => exact Prod.ext rfl (congrFun retraction j)

end Yulang.I145.C697.Heads
