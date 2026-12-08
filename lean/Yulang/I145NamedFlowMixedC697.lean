import Yulang.I145NamedFlowCodeC697

namespace Yulang.I145.C697.Heads

open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration
open Yulang.I145.C697.Rows (Test checks checks_subst)
open Yulang.I145.C696.Readback (cleanCode cleanCode_eval)

abbrev Names (Cap : Type) (n : Nat) := Named.Slot (Cap ⊕ Fin n)

structure Pending (Cap : Type) (n : Nat) where
  body : CompTerm (Names Cap n)
  needs : List (Test (Names Cap n))

def Pending.Up (p : Pending Cap n) (val : Names Cap n → Computation) (out : Computation) : Prop :=
  checks val p.needs ∧ Comp.le Common.model (p.body.eval Common.model val) out

def transformed (p : Problem n) (before : Pending Cap n) : Pending Cap n :=
  ⟨cleanCode (before.body.subst (substitution p)),before.needs.map (Test.subst (substitution p))⟩

def eliminate (s : Nat) (p : Problem n) (before : Pending Cap n) : Option (Pending Cap n) :=
  if CommonRowHeadFlow.check (p.semantics s) then some (transformed p before) else none

private theorem actual_sem (s : Nat) (p : Problem n) (before : Pending Cap n)
    (cap : Cap → Computation) (free : Fin n → Computation) (out : Computation) :
    (transformed p before).Up (Named.decode s (Sum.elim cap free)) out ↔
      before.Up (assignments s p cap free) out := by
  have equiv := trackedRows_exact s p cap free
  unfold Pending.Up transformed
  simp only [checks_subst,cleanCode_eval,CompTerm.eval_subst,equiv]

/-- An actual emitted ledger and body: row conditions are solved,
but constraints on values and captured rows keep their exact meaning. -/
theorem actual_solved_models (s : Nat) (p : Problem n) (before after : Pending Cap n)
    (ran : eliminate s p before = some after) (cap : Cap → Computation) (out : Computation) :
    (∃ old : Fin n → Computation, CommonRowHeadFlow.Models (p.semantics s) (fun i => (old i).2) ∧
      before.Up (Named.decode s (Sum.elim cap old)) out) ↔
    ∃ free : Fin n → Computation, after.Up (Named.decode s (Sum.elim cap free)) out := by
  unfold eliminate at ran
  split at ran
  · rename_i checked
    obtain rfl := Option.some.inj ran.symm
    constructor
    · rintro ⟨old,valid,saved⟩
      exact ⟨old,(actual_sem s p before cap old out).mpr
        (model_retraction s p cap old valid ▸ saved)⟩
    · rintro ⟨free,typed⟩
      let points := fun i => assignments s p cap free (.parameter (.inr i))
      refine ⟨points,checked_name_models s p cap free checked,?_⟩
      exact (actual_sem s p before cap free out).mp typed
  · cases ran

theorem rejected_only_row_models (s : Nat) (p : Problem n) (before : Pending Cap n)
    (no : eliminate s p before = none) (old : Fin n → Computation) :
    ¬ CommonRowHeadFlow.Models (p.semantics s) (fun i => (old i).2) := by
  intro model
  have checked := CommonRowHeadFlow.models_check model
  simp [eliminate,checked] at no

namespace Examples

def twoCalls : Problem 3 :=
  ⟨[.flow 0 1,.flow 0 2],[(1,102),(2,103)]⟩

def oneRow : CompTerm (Names Empty 3) :=
  ⟨.base .unit,.join (.var (.parameter (.inr 1))) (.var (.parameter (.inr 2)))⟩

def conflict : Problem 3 :=
  {twoCalls with flow := twoCalls.flow ++ [.pure 1]}

#guard (eliminate 1 twoCalls (⟨oneRow,[]⟩ : Pending Empty 3)).isSome
#guard (eliminate 1 conflict (⟨oneRow,[]⟩ : Pending Empty 3)).isNone
#guard propagated twoCalls 1 == [102]
#guard propagated twoCalls 2 == [103]

end Examples
end Yulang.I145.C697.Heads
