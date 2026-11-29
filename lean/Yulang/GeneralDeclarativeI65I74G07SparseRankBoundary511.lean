import Yulang.GeneralDeclarativeI65I74G07CompactOldEscape511

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeK2Graph321 (Descends)
open GeneralDeclarativeGraphRows321 (structural)
open GeneralDeclarativeWitnessRank350 (rank)
open List410 (ExactEscapeWire checkExactEscape exact_escape_tracks_original_edge410 colour)

theorem an_old_dense_certificate_cannot_omit_both_ends_of_an_actual_root_edge511
    (s : Raw511) (site child : Nat) (w : ExactEscapeWire)
    (checked : checkExactEscape s site w = true)
    (edge : Descends (structural s) site child) :
    min site child < w.ranks.length := by
  have zero : w.side site = 0 :=
    of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2)
  have one : w.side child = 1 :=
    exact_escape_tracks_original_edge410 checked (by simp [zero]) edge
  by_cases enough : min site child < w.ranks.length
  · exact enough
  · have short : w.ranks.length ≤ min site child := Nat.le_of_not_gt enough
    have atRoot : w.ranks.length ≤ site := Nat.le_trans short (Nat.min_le_left _ _)
    have atChild : w.ranks.length ≤ child := Nat.le_trans short (Nat.min_le_right _ _)
    have eq : w.side site = w.side child := by
      simp [ExactEscapeWire.side,rank,List.getElem?_eq_none atRoot,List.getElem?_eq_none atChild]
    exact False.elim (Nat.zero_ne_one (zero.symm.trans (eq.trans one)))

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
