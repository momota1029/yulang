import Yulang.GeneralDeclarativeI65I74G21DifferentActualRowsChangeReturn539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open PresenceNormalForm (Atom)

def markerForEachRow539 (p : RowPoint539) : Common.Occurrence := (p.code,[])

def universalSeparatingRows539 (atoms : List (Atom Nat)) : RowAssignment539 :=
  fun name occurrence =>
    occurrence.2 = [] ∧
    ¬ RowReach539 atoms (rowPointOfCode539 occurrence.1) .empty ∧
    RowReach539 atoms (rowPointOfCode539 occurrence.1) (.named name)

theorem one_row_assignment_simultaneously_realizes_every_nonforced_origin539
    (atoms : List (Atom Nat)) :
    FitsUnaryRowSlice539 atoms (universalSeparatingRows539 atoms) := by
  intro ord x y read occurrence present
  have incoming := an_actual_unary_atom_is_a_reachability_step539 read
  cases x with
  | empty => cases present
  | named n =>
    obtain ⟨kind,nonforced,path⟩ := present
    have together := row_reach_transitive539 path incoming
    cases y with
    | empty => exact False.elim (nonforced together)
    | named q => exact ⟨kind,nonforced,together⟩

theorem a_nonforced_named_row_contains_its_own_distinct_occurrence_in_the_separating_assignment539
    {atoms : List (Atom Nat)} {p : RowPoint539}
    (allowed : ¬ RowReach539 atoms p .empty) :
    rowPointUnder539 (universalSeparatingRows539 atoms) p (markerForEachRow539 p) := by
  cases p with
  | empty => exact False.elim (allowed (row_reach_reflexive539 _ _))
  | named n =>
    refine ⟨rfl,?_,?_⟩
    · simpa [markerForEachRow539] using allowed
    · simpa [markerForEachRow539] using (row_reach_reflexive539 atoms (.named n))

theorem one_actual_row_assignment_detects_all_unary_nonentailments_simultaneously539
    (atoms : List (Atom Nat)) (a b : RowPoint539) :
    Common.rowLe (rowPointUnder539 (universalSeparatingRows539 atoms) a)
      (rowPointUnder539 (universalSeparatingRows539 atoms) b) ↔
      sealedRowEntails539 atoms a b := by
  constructor
  · intro holds
    by_cases forced : RowReach539 atoms a .empty
    · exact .inr (.inl forced)
    · have present := a_nonforced_named_row_contains_its_own_distinct_occurrence_in_the_separating_assignment539 forced
      have moved := holds _ present
      cases b with
      | empty => exact False.elim moved
      | named n =>
        have path : RowReach539 atoms a (.named n) := by simpa [markerForEachRow539] using moved.2.2
        exact .inr (.inr path)
  · intro path
    exact (every_unary_row_slice_inclusion_is_exactly_reachability_or_forced_empty539 atoms a b).mpr
      path _ (one_row_assignment_simultaneously_realizes_every_nonforced_origin539 atoms)

theorem universal_row_equality_is_realized_exactly_in_one_separating_assignment539
    (atoms : List (Atom Nat)) (a b : RowPoint539) :
    rowPointUnder539 (universalSeparatingRows539 atoms) a =
      rowPointUnder539 (universalSeparatingRows539 atoms) b ↔ computeRowEqs539 atoms a b = true := by
  have ab := one_actual_row_assignment_detects_all_unary_nonentailments_simultaneously539 atoms a b
  have ba := one_actual_row_assignment_detects_all_unary_nonentailments_simultaneously539 atoms b a
  constructor
  · intro same
    have a' := ab.mp (by rw [same]; exact Common.rowLe_refl _)
    have b' := ba.mp (by rw [same]; exact Common.rowLe_refl _)
    exact Bool.and_eq_true_iff.mpr
      ⟨(row_worklist_inclusion_computes_the_exact_unary_row_consequence539 ..).mpr a',
       (row_worklist_inclusion_computes_the_exact_unary_row_consequence539 ..).mpr b'⟩
  · intro yes
    have bits := Bool.and_eq_true_iff.mp yes
    exact Common.rowLe_antisymm
      (ab.mpr ((row_worklist_inclusion_computes_the_exact_unary_row_consequence539 ..).mp bits.1))
      (ba.mpr ((row_worklist_inclusion_computes_the_exact_unary_row_consequence539 ..).mp bits.2))

end Yulang.G21OriginalKind535
