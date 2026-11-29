import Yulang.GeneralDeclarativeI65I74G07CompactSparseProducer511
import Yulang.GeneralDeclarativeI65I74G07C415CompleteCompactPacket511

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open List410 (ExactEscapeWire checkExactEscape)
open ClosedResidual415 (ClosedWire RowsWire ClosedRows ClosedParent ClosedChild VerifiedClosed
  readCandidate415 readRows415 readParent415 readChild415 replayClosed415 query415)

theorem C415_parent_source_read_depends_only_on_its_original_rank_boolean511
    {s : State} {q : Request} (rows : ClosedRows s q) (idx : Nat) (a b : ExactEscapeWire)
    (same : checkExactEscape s.core.current.ordinary rows.intSlot a =
      checkExactEscape s.core.current.ordinary rows.intSlot b) :
    readParent415 rows idx a = readParent415 rows idx b := by
  unfold readParent415
  cases got : readCandidate415 s q idx
  · rfl
  · simp only [Bind.bind,Option.bind]
    by_cases yes : checkExactEscape s.core.current.ordinary rows.intSlot a = true
    · have yesB : checkExactEscape s.core.current.ordinary rows.intSlot b = true := same.symm.trans yes
      simp only [dite_eq_left yes,dite_eq_left yesB]
    · have noB : ¬ checkExactEscape s.core.current.ordinary rows.intSlot b = true := fun h => yes (same.trans h)
      simp only [dite_eq_right yes,dite_eq_right noB]

theorem C415_child_source_read_depends_only_on_its_original_rank_boolean511
    {s : State} {q : Request} {rows : ClosedRows s q} (parent : ClosedParent rows)
    (idx : Nat) (a b : ExactEscapeWire)
    (same : checkExactEscape s.core.current.ordinary rows.strSlot a =
      checkExactEscape s.core.current.ordinary rows.strSlot b) :
    readChild415 parent idx a = readChild415 parent idx b := by
  unfold readChild415
  cases got : readCandidate415 s (query415 q parent.childRole rows.residual) idx
  · rfl
  · simp only [Bind.bind,Option.bind]
    by_cases yes : checkExactEscape s.core.current.ordinary rows.strSlot a = true
    · have yesB : checkExactEscape s.core.current.ordinary rows.strSlot b = true := same.symm.trans yes
      simp only [dite_eq_left yes,dite_eq_left yesB]
    · have noB : ¬ checkExactEscape s.core.current.ordinary rows.strSlot b = true := fun h => yes (same.trans h)
      simp only [dite_eq_right yes,dite_eq_right noB]


def rekeyC415Escapes511 (w : ClosedWire) (root int residual str : ExactEscapeWire) : ClosedWire :=
  ⟨w.rows,w.parentOrdinal,w.childOrdinal,root,int,residual,str⟩

theorem C415_exact_replay_reads_only_four_rank_check_booleans511
    (p : Problem) (w : ClosedWire) (root int residual str : ExactEscapeWire)
    (same : ∀ a, readRows415 p w.rows = some a →
      let s := p.state.core.current.ordinary
      checkExactEscape s a.root w.rootEscape = checkExactEscape s a.root root ∧
      checkExactEscape s a.intSlot w.intEscape = checkExactEscape s a.intSlot int ∧
      checkExactEscape s a.residual w.childEscape = checkExactEscape s a.residual residual ∧
      checkExactEscape s a.strSlot w.strEscape = checkExactEscape s a.strSlot str) :
    replayClosed415 p w = replayClosed415 p (rekeyC415Escapes511 w root int residual str) := by
  unfold replayClosed415
  dsimp only [rekeyC415Escapes511]
  cases got : readRows415 p w.rows with
  | none => rfl
  | some a =>
    simp only [Bind.bind,Option.bind]
    obtain ⟨hroot,hint,hres,hstr⟩ := same a got
    by_cases atRoot : checkExactEscape p.state.core.current.ordinary a.root w.rootEscape = true
    · have rootNew : checkExactEscape p.state.core.current.ordinary a.root root = true :=
        hroot.symm.trans atRoot
      simp only [dite_eq_left atRoot,dite_eq_left rootNew]
      by_cases atSub : checkExactEscape p.state.core.current.ordinary a.residual w.childEscape = true
      · have subNew : checkExactEscape p.state.core.current.ordinary a.residual residual = true :=
          hres.symm.trans atSub
        simp only [dite_eq_left atSub,dite_eq_left subNew]
        rw [C415_parent_source_read_depends_only_on_its_original_rank_boolean511 a w.parentOrdinal
          w.intEscape int hint]
        cases found : readParent415 a w.parentOrdinal int with
        | none => rfl
        | some parent =>
          dsimp only []
          rw [C415_child_source_read_depends_only_on_its_original_rank_boolean511 parent w.childOrdinal
            w.strEscape str hstr]
      · have subNew : ¬ checkExactEscape p.state.core.current.ordinary a.residual residual = true :=
          fun h => atSub (hres.trans h)
        simp only [dite_eq_right atSub,dite_eq_right subNew]
    · have rootNew : ¬ checkExactEscape p.state.core.current.ordinary a.root root = true :=
        fun h => atRoot (hroot.trans h)
      simp only [dite_eq_right atRoot,dite_eq_right rootNew]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
