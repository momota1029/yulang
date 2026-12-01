import Yulang.GeneralDeclarativeI65I74G07SparseEscapeRepresentation511

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeGraphRows321 (literal_head)
open List410 (ExactEscapeWire checkExactEscape colour aliasRanks aliasRow exactShapeEscape)

def highRawEscapeSite511 (n : Nat) : Raw511 :=
  ⟨⟨[],[]⟩,[⟨n,.primitive (.scalar .int) [.variable (n+1)]⟩]⟩

def twoEntryEscape511 (n : Nat) : SparseOldEscape511 := ⟨[(n,0),(n+1,1)],[0,1]⟩

theorem two_sparse_entries_pass_for_arbitrarily_high_actual_raw_sites511 (n : Nat) :
    checkSparseOldEscape511 (highRawEscapeSite511 n) n (twoEntryEscape511 n) = true := by
  have neq : (n+1 == n) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_succ_self n))
  have a : (twoEntryEscape511 n).lookup n = 0 := by simp [twoEntryEscape511,SparseOldEscape511.lookup]
  have b : (twoEntryEscape511 n).lookup (n+1) = 1 := by
    simp [twoEntryEscape511,SparseOldEscape511.lookup,List.lookup,neq]
  simp [checkSparseOldEscape511,checkEscapeByRankLookup511, highRawEscapeSite511,
    aliasRanks,aliasRow,exactShapeEscape,GeneralDeclarativeGraphRows321.shapeOf,
    GeneralDeclarativeK2Graph321.arguments,GeneralDeclarativeK2Graph321.Shape.children,a,b,colour, show (twoEntryEscape511 n).palette = [0,1] from rfl]

theorem any_old_dense_list_at_the_same_raw_site_has_more_than_n_entries511
    (n : Nat) (w : ExactEscapeWire) (ok : checkExactEscape (highRawEscapeSite511 n) n w = true) :
    n < w.ranks.length := by
  have edge : GeneralDeclarativeK2Graph321.Descends (GeneralDeclarativeGraphRows321.structural
      (highRawEscapeSite511 n)) n (n+1) :=
    ⟨_,literal_head (exp := .primitive (.scalar .int) [.variable (n+1)])
      List.mem_cons_self rfl, List.mem_cons_self⟩
  have long := an_old_dense_certificate_cannot_omit_both_ends_of_an_actual_root_edge511 _ _ _ _ ok edge
  simpa [Nat.min_eq_left (Nat.le_succ n)] using long

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
