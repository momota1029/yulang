import Yulang.GeneralDeclarativeI65I74G07CompactSparseC415Packet511

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open GeneralDeclarativeWitnessDeclaredState357 (point)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open GeneralDeclarativeGraphRows321 (observed)
open List410 (checkExactEscape exact_escape_refutes_raw_root_K2410)
open ClosedResidual415 (ClosedRows ClosedParent ClosedChild VerifiedClosed readRows415
  readCandidate415 readParent415 readChild415 replayClosed415 query415)

theorem direct_sparse_rank_success_refutes_the_same_raw_cycle511
    {s : Raw511} {site : Nat} {w : SparseOldEscape511}
    (yes : checkSparseOldEscape511 s site w = true) : ¬AliasCycle s (observed s) site :=
  exact_escape_refutes_raw_root_K2410
    ((expansion_of_any_sparse_certificate_preserves_the_exact_check511 s site w).trans yes)

private theorem no_cycle_at_the_single_original_argument511
    {s : State} {q : Request} {n : Nat} (args : q.demand.arguments = [point n])
    (safe : ¬AliasCycle s.core.current.ordinary (observed s.core.current.ordinary) n) :
    ¬RootCycle s q := by
  rintro ⟨v,used,called⟩
  rw [args] at used
  cases List.mem_singleton.mp used
  exact safe called

def readSparseC415Parent511 {s : State} {q : Request} (a : ClosedRows s q)
    (j : Nat) (w : SparseOldEscape511) : Option (ClosedParent a) := do
  let candidate ← readCandidate415 s q j
  if yes : checkSparseOldEscape511 s.core.current.ordinary a.intSlot w = true then
    readParentBodyFromSafeCandidate511 a candidate (direct_sparse_rank_success_refutes_the_same_raw_cycle511 yes)
  else none

def readSparseC415Child511 {s : State} {q : Request} {a : ClosedRows s q} (par : ClosedParent a)
    (j : Nat) (w : SparseOldEscape511) : Option (ClosedChild par) := do
  let candidate ← readCandidate415 s (query415 q par.childRole a.residual) j
  if yes : checkSparseOldEscape511 s.core.current.ordinary a.strSlot w = true then
    readChildBodyFromSafeCandidate511 par candidate (direct_sparse_rank_success_refutes_the_same_raw_cycle511 yes)
  else none

theorem direct_sparse_parent_read_is_the_same_exact_original_field_read511
    {s : State} {q : Request} (a : ClosedRows s q) (j : Nat) (w : SparseOldEscape511) :
    readSparseC415Parent511 a j w =
      readParent415 a j (historyOfSparse511 s.core.current.ordinary a.intSlot w) := by
  unfold readSparseC415Parent511 readParent415
  cases g : readCandidate415 s q j with
  | none => rfl
  | some candidate =>
    dsimp only [Bind.bind,Option.bind]
    have same := expansion_of_any_sparse_certificate_preserves_the_exact_check511 s.core.current.ordinary a.intSlot w
    by_cases yes : checkSparseOldEscape511 s.core.current.ordinary a.intSlot w = true
    · have dense := same.trans yes
      rw [dite_eq_left yes,dite_eq_left dense]
      rfl
    · have dense : ¬ checkExactEscape s.core.current.ordinary a.intSlot
          (historyOfSparse511 s.core.current.ordinary a.intSlot w) = true := fun h => yes (same.symm.trans h)
      rw [dite_eq_right yes,dite_eq_right dense]

theorem direct_sparse_child_read_is_the_same_exact_original_field_read511
    {s : State} {q : Request} {a : ClosedRows s q} (par : ClosedParent a) (j : Nat) (w : SparseOldEscape511) :
    readSparseC415Child511 par j w =
      readChild415 par j (historyOfSparse511 s.core.current.ordinary a.strSlot w) := by
  unfold readSparseC415Child511 readChild415
  cases g : readCandidate415 s (query415 q par.childRole a.residual) j with
  | none => rfl
  | some candidate =>
    dsimp only [Bind.bind,Option.bind]
    have same := expansion_of_any_sparse_certificate_preserves_the_exact_check511 s.core.current.ordinary a.strSlot w
    by_cases yes : checkSparseOldEscape511 s.core.current.ordinary a.strSlot w = true
    · have dense := same.trans yes
      rw [dite_eq_left yes,dite_eq_left dense]
      rfl
    · have dense : ¬ checkExactEscape s.core.current.ordinary a.strSlot
          (historyOfSparse511 s.core.current.ordinary a.strSlot w) = true := fun h => yes (same.symm.trans h)
      rw [dite_eq_right yes,dite_eq_right dense]

def replaySparseC415Direct511 (p : Problem) (w : CompactSparseC415Packet511) : Option (VerifiedClosed p) := do
  let a ← readRows415 p w.rows
  let s := p.state.core.current.ordinary
  if root : checkSparseOldEscape511 s a.root w.rootEscape = true then
    if residual : checkSparseOldEscape511 s a.residual w.childEscape = true then
      let parent ← readSparseC415Parent511 a w.parentOrdinal w.intEscape
      let child ← readSparseC415Child511 parent w.childOrdinal w.strEscape
      pure ⟨a,parent,child,
        no_cycle_at_the_single_original_argument511 a.requested
          (direct_sparse_rank_success_refutes_the_same_raw_cycle511 root),
        no_cycle_at_the_single_original_argument511 rfl
          (direct_sparse_rank_success_refutes_the_same_raw_cycle511 residual)⟩
    else none
  else none

theorem direct_sparse_replay_never_changes_any_legacy_result511
    (p : Problem) (w : CompactSparseC415Packet511) :
    replaySparseC415Direct511 p w = replaySparseC415ByExpansion511 p w := by
  unfold replaySparseC415Direct511 replaySparseC415ByExpansion511 expandC415Escapes511
  cases got : readRows415 p w.rows with
  | none => rfl
  | some a =>
    have sameRoot := expansion_of_any_sparse_certificate_preserves_the_exact_check511 p.state.core.current.ordinary
      a.root w.rootEscape
    have sameSub := expansion_of_any_sparse_certificate_preserves_the_exact_check511 p.state.core.current.ordinary
      a.residual w.childEscape
    simp only [Bind.bind,Option.bind,Pure.pure,replayClosed415,got]
    by_cases root : checkSparseOldEscape511 p.state.core.current.ordinary a.root w.rootEscape = true
    · have rootOld := sameRoot.trans root
      simp only [dite_eq_left root,dite_eq_left rootOld]
      by_cases sub : checkSparseOldEscape511 p.state.core.current.ordinary a.residual w.childEscape = true
      · have subOld := sameSub.trans sub
        simp only [dite_eq_left sub,dite_eq_left subOld]
        rw [direct_sparse_parent_read_is_the_same_exact_original_field_read511]
        cases found : readParent415 a w.parentOrdinal
            (historyOfSparse511 p.state.core.current.ordinary a.intSlot w.intEscape) with
        | none => rfl
        | some par =>
          dsimp only []
          rw [direct_sparse_child_read_is_the_same_exact_original_field_read511]
      · have subOld : ¬ checkExactEscape p.state.core.current.ordinary a.residual
            (historyOfSparse511 p.state.core.current.ordinary a.residual w.childEscape) = true :=
          fun yes => sub (sameSub.symm.trans yes)
        simp only [dite_eq_right sub,dite_eq_right subOld]
    · have rootOld : ¬ checkExactEscape p.state.core.current.ordinary a.root
          (historyOfSparse511 p.state.core.current.ordinary a.root w.rootEscape) = true :=
        fun yes => root (sameRoot.symm.trans yes)
      simp only [dite_eq_right root,dite_eq_right rootOld]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
