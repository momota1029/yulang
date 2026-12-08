import Yulang.I145FlowExtractionC697

/-! Executed checked extraction/set-of-models pipeline. Staged as a
transformation of the single encoder's ledger, not a source dispatcher. -/
namespace Yulang.I145.C697.Heads

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C697.Rows (Test checks)

def residual (before : Pending Cap n) : Pending Cap n :=
  ⟨before.body,(partition before.needs).2⟩

def closeRows (s : Nat) (before : Pending Cap n) : Option (Pending Cap n) :=
  eliminate s (partition before.needs).1 (residual before)

theorem interpreted_extraction_exact (s : Nat) (before : Pending Cap n)
    (cap : Cap → Computation) (old : Fin n → Computation) (out : Computation) :
    before.Up (Named.decode s (Sum.elim cap old)) out ↔
      CommonRowHeadFlow.Models ((partition before.needs).1.semantics s) (fun i => (old i).2) ∧
      (residual before).Up (Named.decode s (Sum.elim cap old)) out := by
  unfold Pending.Up residual
  exact (and_congr (partition_exact s cap old before.needs) Iff.rfl).trans and_assoc

theorem actual_closeRows_exact (s : Nat) (before after : Pending Cap n)
    (ran : closeRows s before = some after) (cap : Cap → Computation) (out : Computation) :
    (∃ old : Fin n → Computation, before.Up (Named.decode s (Sum.elim cap old)) out) ↔
      ∃ free : Fin n → Computation, after.Up (Named.decode s (Sum.elim cap free)) out :=
  (exists_congr (fun old => interpreted_extraction_exact s before cap old out)).trans
    (actual_solved_models s _ _ after ran cap out)

theorem impossible_before_stays_separate_from_source_rejection (s : Nat)
    (before : Pending Cap n) (ran : closeRows s before = none)
    (cap : Cap → Computation) (old : Fin n → Computation) (out : Computation) :
    ¬ before.Up (Named.decode s (Sum.elim cap old)) out := by
  intro yes
  exact rejected_only_row_models s _ _ ran old ((interpreted_extraction_exact s before cap old out).mp yes).1

namespace Guards

abbrev Key := Names Bool 3
def localRow (j : Fin 3) : RowTerm Key := .var (.parameter (.inr j))
def fixed (atKey : Bool) : RowTerm Key := .var (.parameter (.inl atKey))

def batch : Pending Bool 3 := ⟨.pure (.base .unit),
  [.effect (.join (localRow 0) (.var (.operation 33))) (localRow 1),
    .effect (.join (localRow 0) (.var (.operation 39))) (localRow 2),
    .effect (fixed true) (.join (localRow 0) (fixed false))]⟩

#guard ((partition batch.needs).1.required.map Prod.snd) == [33,39]
#guard ((partition batch.needs).2.length) == 1
#guard ((closeRows 1 batch).map (fun p => p.needs.length)) == some 1
#guard (closeRows 1 {batch with needs := batch.needs ++ [.effect (localRow 1) .empty]}).isNone

end Guards
end Yulang.I145.C697.Heads
