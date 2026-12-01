import Yulang.GeneralDeclarativeI65I74G21RowExactWorklist539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open PresenceNormalForm (Atom)

def checkAllUnary539 (atoms : List (Atom Nat)) : Bool :=
  atoms.all (fun a => (readActualRowAtom539 a).isSome)

def EntireUnaryAtoms539 (atoms : List (Atom Nat)) : Prop :=
  ∀ r ∈ atoms, ∃ a b : RowPoint539, r = .rowLe a.term b.term

theorem unary_guard_accepts_exactly_complete_input_shape539 (atoms : List (Atom Nat)) :
    checkAllUnary539 atoms = true ↔ EntireUnaryAtoms539 atoms := by
  unfold checkAllUnary539 EntireUnaryAtoms539
  rw [List.all_eq_true]
  apply forall_congr'
  intro atom
  apply imp_congr_right
  intro _
  constructor
  · intro yes
    cases read : readActualRowAtom539 atom with
    | none => rw [read] at yes; cases yes
    | some e => exact ⟨e.1,e.2,read_row_atom_preserves_direction_kind_and_full_point_shape539.mp read⟩
  · rintro ⟨a,b,rfl⟩
    simp [(read_row_atom_preserves_direction_kind_and_full_point_shape539 (x:=a) (y:=b)).mpr rfl]

def computeSourceNamedRowEquality539 (s : State) (pos : Positions p)
    (a b : OriginalRowSite539 p) : Option Bool :=
  if (readOriginalNamedRow539 s pos a).isSome && (readOriginalNamedRow539 s pos b).isSome &&
       checkAllUnary539 (normalAtoms537 s)
  then some (computeRowEqs539 (normalAtoms537 s) (.named a.name) (.named b.name))
  else none

theorem computed_original_row_match_is_valid_in_every_fitting_model539
    {s : State} {pos : Positions p} {a b : OriginalRowSite539 p}
    (yes : computeSourceNamedRowEquality539 s pos a b = some true) :
    ∀ m, Fits s m → (m.assignment a.name).2 = (m.assignment b.name).2 := by
  unfold computeSourceNamedRowEquality539 at yes
  split at yes
  · have pair := Option.some.inj yes
    have exact := (row_worklist_equality_exactly_matches_every_unary_row_slice_solution539 ..).mp pair
    intro m fits
    exact exact _ (every_old_fit_projects_to_the_original_unary_row_slice539 fits)
  · cases yes

theorem source_row_calculator_does_not_return_false_for_unsupported_atoms_or_missing_sites539
    {s : State} {pos : Positions p} {a b : OriginalRowSite539 p}
    (no : ¬ EntireUnaryAtoms539 (normalAtoms537 s) ∨
      (readOriginalNamedRow539 s pos a).isSome = false ∨
      (readOriginalNamedRow539 s pos b).isSome = false) :
    computeSourceNamedRowEquality539 s pos a b = none := by
  rcases no with malformed | noA | noB
  · have noGuard : checkAllUnary539 (normalAtoms537 s) = false := by
      cases g : checkAllUnary539 (normalAtoms537 s)
      · rfl
      · exact False.elim (malformed ((unary_guard_accepts_exactly_complete_input_shape539 _).mp g))
    simp [computeSourceNamedRowEquality539,noGuard]
  · simp [computeSourceNamedRowEquality539,noA]
  · simp [computeSourceNamedRowEquality539,noB]

end Yulang.G21OriginalKind535
