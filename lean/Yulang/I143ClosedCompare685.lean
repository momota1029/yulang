import Yulang.I143ClosedDepth685

namespace Yulang.I143.C685.ClosedCompare
open Common (Ty rowLe)
open C681.Rectangles (T)
open ClosedDepth (Code denote height)
open DeliverDecision (snapshot)
open Yulang.I143.C684

def check (t : Code) : Bool :=
  (List.range (height t + 1)).all (fun d => snapshot d 1 (Common.observeTy d (denote t)))

theorem checked_depth (t : Code) (good : check t = true) (d : Nat) (h : d ≤ height t) :
    snapshot d 1 (Common.observeTy d (denote t)) = true := by
  exact List.all_eq_true.mp good d (List.mem_range.mpr (Nat.lt_succ_of_le h))

theorem one_rank (Q : T) (d r : Nat) (yes : snapshot d 1 Q = true) :
    snapshot d r Q = true := by
  cases d <;> cases r <;> simp_all [snapshot]

theorem beyond (t : Code) (d : Nat) (large : height t ≤ d) :
    snapshot d 1 (Common.observeTy d (denote t)) =
      snapshot (height t) 1 (Common.observeTy (height t) (denote t)) := by
  have same := ClosedDepth.stable t d (height t) large (Nat.le_refl _)
  rw [same]
  have hd : d ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (ClosedDepth.height_pos t) large)
  have hh : height t ≠ 0 := Nat.ne_of_gt (ClosedDepth.height_pos t)
  simp [snapshot,hd,hh]

theorem exact_lower (t : Code) :
    Common.Subtype (denote t) RankOne.candidate ↔ check t = true := by
  have empty (d : Nat) : EmptyRows.Empty (Common.observeTy d (denote t)) :=
    TermBoundary.observed_empty Empty.elim (fun x => x.elim) (fun x => x.elim) t d
  constructor
  · intro below
    apply List.all_eq_true.mpr
    intro d _
    exact (DeliverDecision.snapshot_exact _ (empty d) d 1).mp (below d 1)
  · intro good d r
    apply (DeliverDecision.snapshot_exact _ (empty d) d r).mpr
    apply one_rank _ d r
    by_cases h : d ≤ height t
    · exact checked_depth t good d h
    · rw [beyond t d (Nat.le_of_lt (Nat.lt_of_not_ge h))]
      exact checked_depth t good _ (Nat.le_refl _)

theorem exact_original (t : Code) :
    (∀ v, Common.Subtype (denote t) (ConflictTag.family v)) ↔ check t = true :=
  (CorrelatedTransfer.subtype_iff (denote t)).symm.trans (exact_lower t)

end Yulang.I143.C685.ClosedCompare
