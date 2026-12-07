import Yulang.I144OutputC690
import Yulang.I143CertifiedRigid679

/-! Uniform certification for *any* finite normalized ground residual
whose clauses pass the existing grammar/width check. This is one
general rule and does not recognize examples or choose a solver result
as a premise of the source fragment. -/
namespace Yulang.I144.C690.GroundClosure
open Yulang.I141.C675 (Alternative eraseZeroUniversals solveClause)
open CommonEffectClauseNormalisation (normalise normalise_exact Satisfiable)
open CommonEffectClauses (Clause)
open CommonEffectRequestGeneration (Computation)
open CommonEffectFormula (Formula)
open Core.PresenceGeneration (extend)
open Yulang.I143.C679
variable {s : Nat}
abbrev Fm (s : Nat) := Formula s (Option Empty)

structure Packet (f : Fm s) where
  cs : List (Clause s (Option Empty))
  models : ∀ c : Computation, Satisfiable (extend Empty.elim c) cs ↔ f.Holds (extend Empty.elim c)

def packet (f : Fm s) : Option (Packet f) :=
  let clean := eraseZeroUniversals f
  match h : normalise clean with
  | some cs => some ⟨cs,fun c =>
    (normalise_exact _ _ h _).trans (Yulang.I141.C676.erase_zero_universals_exact f (extend Empty.elim c))⟩
  | none =>
    let prep := CommonEffectPreparedGeneration.prepare clean
    match h2 : normalise prep with
    | none => none
    | some cs => some ⟨cs,fun c =>
      (normalise_exact _ _ h2 _).trans ((CommonEffectPreparedGeneration.prepare_exact clean _).trans
        (Yulang.I141.C676.erase_zero_universals_exact f (extend Empty.elim c)))⟩

structure Closed (f : Fm s) where
  alternatives : List (Alternative s)
  sound : ∀ a ∈ alternatives, ∀ (r : a.RParameters) (v : a.VParameters),
    f.Holds (extend Empty.elim (a.instantiate r v))
  completeness : ∀ c, f.Holds (extend Empty.elim c) →
    ∃ a ∈ alternatives, ∃ (r : a.RParameters) (v : a.VParameters),
      Common.CompEquivalent (a.instantiate r v) c

def finish (f : Fm s) (p : Packet f) (checked : p.cs.all CertifiedRigid.checked = true) : Closed f where
  alternatives := p.cs.flatMap solveClause
  sound := by
    intro a mem r v
    obtain ⟨c,part,member⟩ := List.mem_flatMap.mp mem
    exact (p.models _).mp ⟨c,part,(Yulang.I141.C676.solve_clause_members_model _ _ member r v).2⟩
  completeness := by
    intro c model
    obtain ⟨clause,mem,held⟩ := (p.models c).mpr model
    obtain ⟨a,m,rows,vals,eq⟩ := CertifiedRigid.checked_readback clause
      (List.all_eq_true.mp checked clause mem) c held
    exact ⟨a,List.mem_flatMap.mpr ⟨clause,mem,m⟩,rows,vals,eq⟩

def close (f : Fm s) : Option (Closed f) := do
  let p ← packet f
  if okay : p.cs.all CertifiedRigid.checked = true then some (finish f p okay) else none

theorem empty (f : Fm s) (q : Closed f) (no : q.alternatives = []) (c : Computation) :
    ¬ f.Holds (extend Empty.elim c) := by
  intro h
  obtain ⟨a,mem,_,_,_⟩ := q.completeness c h
  rw [no] at mem
  exact List.not_mem_nil mem

end Yulang.I144.C690.GroundClosure
