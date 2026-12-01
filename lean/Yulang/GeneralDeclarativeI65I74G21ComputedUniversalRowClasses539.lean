import Yulang.GeneralDeclarativeI65I74G21UniversalSeparatingRows539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open PresenceNormalForm (Atom)
open GeneralDeclarativeI65 (State Model Fits)

def knownRowNames539 (table : RowAwareTable539 n) : List Nat :=
  (List.finRange n).filterMap fun i =>
    match (table i).label with
    | .namedRow name => some name
    | _ => none

theorem every_symbolic_row_has_its_original_name_in_the_computed_roster539
    {table : RowAwareTable539 n} {i : Fin n} {name : Nat}
    (view : (table i).label = .namedRow name) : name ∈ knownRowNames539 table := by
  apply List.mem_filterMap.mpr
  exact ⟨i,List.mem_finRange i,by rw [view]⟩

def computedRowRepresentative539 (atoms : List (Atom Nat)) (names : List Nat) (root : Nat) : Nat :=
  (names.find? fun next => computeRowEqs539 atoms (.named root) (.named next)).getD root

theorem computed_named_row_representative_always_shares_the_same_unary_row_meaning539
    (atoms : List (Atom Nat)) (names : List Nat) (root : Nat) :
    computeRowEqs539 atoms (.named root) (.named (computedRowRepresentative539 atoms names root)) = true := by
  unfold computedRowRepresentative539
  cases found : names.find? (fun next => computeRowEqs539 atoms (.named root) (.named next)) with
  | none =>
    exact (row_worklist_equality_exactly_matches_every_unary_row_slice_solution539 ..).mpr (fun _ _ => rfl)
  | some answer =>
    have accept := List.find?_some found
    exact accept

theorem computed_row_representatives_are_exactly_the_unary_consequence_classes_on_known_names539
    (atoms : List (Atom Nat)) (names : List Nat) {first last : Nat}
    (hitLast : last ∈ names) :
    computedRowRepresentative539 atoms names first = computedRowRepresentative539 atoms names last ↔
      computeRowEqs539 atoms (.named first) (.named last) = true := by
  constructor
  · intro same
    apply (row_worklist_equality_exactly_matches_every_unary_row_slice_solution539 ..).mpr
    intro m fit
    have firstRepr := (row_worklist_equality_exactly_matches_every_unary_row_slice_solution539 ..).mp
      (computed_named_row_representative_always_shares_the_same_unary_row_meaning539 atoms names first) m fit
    have lastRepr := (row_worklist_equality_exactly_matches_every_unary_row_slice_solution539 ..).mp
      (computed_named_row_representative_always_shares_the_same_unary_row_meaning539 atoms names last) m fit
    rw [same] at firstRepr
    exact firstRepr.trans lastRepr.symm
  · intro all
    have meaning := (row_worklist_equality_exactly_matches_every_unary_row_slice_solution539 ..).mp all
    have predicates : (fun n => computeRowEqs539 atoms (.named first) (.named n)) =
         (fun n => computeRowEqs539 atoms (.named last) (.named n)) := by
      funext name
      apply Bool.eq_iff_iff.mpr
      rw [row_worklist_equality_exactly_matches_every_unary_row_slice_solution539,
        row_worklist_equality_exactly_matches_every_unary_row_slice_solution539]
      constructor
      · intro a m fit; exact (meaning m fit).symm.trans (a m fit)
      · intro a m fit; exact (meaning m fit).trans (a m fit)
    unfold computedRowRepresentative539
    rw [predicates]
    have present : (names.find? (fun n => computeRowEqs539 atoms (.named last) (.named n))).isSome = true :=
      List.find?_isSome.mpr ⟨last,hitLast,
        (row_worklist_equality_exactly_matches_every_unary_row_slice_solution539 ..).mpr (fun _ _ => rfl)⟩
    cases e : names.find? (fun n => computeRowEqs539 atoms (.named last) (.named n)) with
    | none => rw [e] at present; cases present
    | some _ => rfl

def computedUniversalRowColors539 (atoms : List (Atom Nat)) (table : RowAwareTable539 n) : Nat → Nat :=
  computedRowRepresentative539 atoms (knownRowNames539 table)

theorem computed_universal_row_classes_are_exact_in_the_separating_assignment539
    (atoms : List (Atom Nat)) (table : RowAwareTable539 n) :
    ExactModelRowColors539 table (universalSeparatingRows539 atoms) (computedUniversalRowColors539 atoms table) := by
  intro i j a b ra rb
  exact (computed_row_representatives_are_exactly_the_unary_consequence_classes_on_known_names539
    atoms _ (every_symbolic_row_has_its_original_name_in_the_computed_roster539 rb)).trans
      (universal_row_equality_is_realized_exactly_in_one_separating_assignment539 atoms (.named a) (.named b)).symm

theorem rows_identified_by_the_computed_classes_are_equal_in_every_old_fit539
    {s : State} {m : Model} (fit : Fits s m)
    {table : RowAwareTable539 n} {i j : Fin n} {a b : Nat}
    (_ra : (table i).label = .namedRow a) (rb : (table j).label = .namedRow b)
    (same : computedUniversalRowColors539 (normalAtoms537 s) table a =
            computedUniversalRowColors539 (normalAtoms537 s) table b) :
    (m.assignment a).2 = (m.assignment b).2 := by
  have one := (computed_row_representatives_are_exactly_the_unary_consequence_classes_on_known_names539
    (normalAtoms537 s) _ (every_symbolic_row_has_its_original_name_in_the_computed_roster539 rb)).mp same
  exact (row_worklist_equality_exactly_matches_every_unary_row_slice_solution539 ..).mp one _
    (every_old_fit_projects_to_the_original_unary_row_slice539 fit)

end Yulang.G21OriginalKind535
