import Yulang.GeneralDeclarativeI65I74G21FiniteSupportEffectProfiles545

namespace Yulang.G21OriginalKind535.FixedEffect545
open Common (Occurrence Row rowLe rowEmpty)

def anchorPoint : Occurrence := (41,[8])
def oneAnchorTable : List (List Occurrence) := [[anchorPoint]]
def oneAnchor : Row := supportRows oneAnchorTable 0
def oneAnchorBounds : Constraints := [(.free 0,.fixed 0),(.free 1,.fixed 0),(.free 2,.fixed 0)]

theorem single_anchor_row_is_exactly_its_one_actual_occurrence (o : Occurrence) :
    oneAnchor o ↔ o = anchorPoint := by
  simp [oneAnchor,supportRows,oneAnchorTable]

theorem rows_bounded_by_one_anchor_are_equal_iff_their_one_membership_agrees
    {a b : Row} (x : rowLe a oneAnchor) (y : rowLe b oneAnchor) :
    a = b ↔ (a anchorPoint ↔ b anchorPoint) := by
  constructor
  · intro h; rw [h]
  · intro h
    funext o
    apply propext
    constructor
    · intro yes
      have eq := (single_anchor_row_is_exactly_its_one_actual_occurrence o).mp (x o yes)
      subst o; exact h.mp yes
    · intro yes
      have eq := (single_anchor_row_is_exactly_its_one_actual_occurrence o).mp (y o yes)
      subst o; exact h.mpr yes

def selectOnlyRow (n : Nat) : Rows := fun m => if n = m then oneAnchor else rowEmpty

theorem each_named_row_can_be_the_only_nonempty_row_in_an_actual_fit (n : Nat) :
    fits oneAnchorBounds (selectOnlyRow n) (supportRows oneAnchorTable) := by
  intro q h
  simp only [oneAnchorBounds,List.mem_cons,List.not_mem_nil,or_false] at h
  have yes (m : Nat) : rowLe (selectOnlyRow n m) oneAnchor := by
    by_cases z : n = m
    · simp [selectOnlyRow,z,Common.rowLe_refl]
    · simp [selectOnlyRow,z,Common.rowEmpty_le]
  rcases h with rfl|rfl|rfl <;> exact yes _

theorem any_distinct_pair_of_row_names_can_be_separated_in_an_actual_fit_of_the_single_anchor
    (a b : Nat) (diff : a ≠ b) :
    ∃ r, fits oneAnchorBounds r (supportRows oneAnchorTable) ∧ r a ≠ r b := by
  refine ⟨selectOnlyRow a,each_named_row_can_be_the_only_nonempty_row_in_an_actual_fit a,?_⟩
  intro equal
  have aOne : selectOnlyRow a a anchorPoint := by
    simpa only [selectOnlyRow,↓reduceIte] using (single_anchor_row_is_exactly_its_one_actual_occurrence anchorPoint).mpr rfl
  rw [equal] at aOne
  simp [selectOnlyRow,diff,rowEmpty] at aOne

theorem every_actual_fit_of_the_single_anchor_identifies_at_least_one_pair_of_the_three_rows
    (r : Rows) (ok : fits oneAnchorBounds r (supportRows oneAnchorTable)) :
    r 0 = r 1 ∨ r 0 = r 2 ∨ r 1 = r 2 := by
  have a : rowLe (r 0) oneAnchor := ok (.free 0,.fixed 0) (by simp [oneAnchorBounds])
  have b : rowLe (r 1) oneAnchor := ok (.free 1,.fixed 0) (by simp [oneAnchorBounds])
  have c : rowLe (r 2) oneAnchor := ok (.free 2,.fixed 0) (by simp [oneAnchorBounds])
  rw [rows_bounded_by_one_anchor_are_equal_iff_their_one_membership_agrees a b,
    rows_bounded_by_one_anchor_are_equal_iff_their_one_membership_agrees a c,
    rows_bounded_by_one_anchor_are_equal_iff_their_one_membership_agrees b c]
  by_cases x : r 0 anchorPoint <;> by_cases y : r 1 anchorPoint <;> by_cases z : r 2 anchorPoint <;>
    simp [x,y,z]

theorem the_single_anchor_has_no_joint_separator_for_all_its_individually_refutable_pairs :
    ¬ ∃ r, fits oneAnchorBounds r (supportRows oneAnchorTable) ∧ r 0 ≠ r 1 ∧ r 0 ≠ r 2 ∧ r 1 ≠ r 2 := by
  rintro ⟨r,ok,a,b,c⟩
  rcases every_actual_fit_of_the_single_anchor_identifies_at_least_one_pair_of_the_three_rows r ok with h|h|h
  · exact a h
  · exact b h
  · exact c h

end Yulang.G21OriginalKind535.FixedEffect545
