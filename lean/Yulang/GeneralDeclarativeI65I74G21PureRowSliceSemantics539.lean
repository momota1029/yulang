import Yulang.GeneralDeclarativeI65I74G21OriginalNamedRow539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Model Fits)
open PresenceNormalForm (Atom)

abbrev RowAssignment539 := Nat → Common.Row

def rowPointUnder539 (m : RowAssignment539) : RowPoint539 → Common.Row
  | .empty => Common.rowEmpty
  | .named n => m n

def FitsUnaryRowSlice539 (atoms : List (Atom Nat)) (m : RowAssignment539) : Prop :=
  ∀ (ord : Nat) (x y : RowPoint539), atoms[ord]? = some (.rowLe x.term y.term) →
    Common.rowLe (rowPointUnder539 m x) (rowPointUnder539 m y)

/-- Sound as a projection of a full fit. Completeness for full fits is not
claimed by this theorem; that requires a row-extension argument. -/
theorem every_old_fit_projects_to_the_original_unary_row_slice539
    {s : State} {m : Model} (fit : Fits s m) :
    FitsUnaryRowSlice539 (normalAtoms537 s) (fun x => (m.assignment x).2) := by
  intro ord x y h
  have meaning := verified_original_row_edge_holds_in_every_old_fit539
    (actual_row_inclusion_reads_the_original_ordinal539.mpr h) m fit
  cases x <;> cases y <;> exact meaning

def RowReach539 (atoms : List (Atom Nat)) (start finish : RowPoint539) : Prop :=
  ∃ steps, ExactRowPath539 atoms start finish steps

theorem row_reach_reflexive539 (atoms : List (Atom Nat)) (p : RowPoint539) :
    RowReach539 atoms p p := ⟨[],.nil p⟩

theorem row_reach_transitive539 {atoms : List (Atom Nat)} {a b c : RowPoint539}
    (first : RowReach539 atoms a b) (last : RowReach539 atoms b c) :
    RowReach539 atoms a c := by
  obtain ⟨steps,path⟩ := first
  induction path with
  | nil => exact last
  | @cons start mid finish ord more h _ ih =>
    obtain ⟨path,here⟩ := ih last
    exact ⟨⟨ord,mid⟩::path,.cons h here⟩

theorem an_actual_unary_atom_is_a_reachability_step539
    {atoms : List (Atom Nat)} {i : Nat} {a b : RowPoint539}
    (edge : atoms[i]? = some (.rowLe a.term b.term)) :
    RowReach539 atoms a b :=
  ⟨[⟨i,b⟩],.cons edge (.nil b)⟩

theorem a_row_reachability_path_is_valid_at_each_occurrence_in_every_slice_solution539
    {atoms : List (Atom Nat)} {m : RowAssignment539} (fit : FitsUnaryRowSlice539 atoms m)
    {a b : RowPoint539} (reachable : RowReach539 atoms a b) :
    Common.rowLe (rowPointUnder539 m a) (rowPointUnder539 m b) := by
  obtain ⟨_,path⟩ := reachable
  induction path with
  | nil => exact Common.rowLe_refl _
  | cons edge _ ih => exact Common.rowLe_trans (fit _ _ _ edge) ih

def sealedRowEntails539 (atoms : List (Atom Nat)) (a b : RowPoint539) : Prop :=
  a = .empty ∨ RowReach539 atoms a .empty ∨ RowReach539 atoms a b

def markerOccurrence539 : Common.Occurrence := (17,[1,-1])

def separatedRows539 (atoms : List (Atom Nat)) (root : RowPoint539) : RowAssignment539 :=
  fun n k => k = markerOccurrence539 ∧ RowReach539 atoms root (.named n)

theorem a_distinguished_occurrence_realizes_every_reachable_named_row_unless_empty_is_reachable539
    {atoms : List (Atom Nat)} {root : RowPoint539} (nonemptyPossible : ¬ RowReach539 atoms root .empty) :
    FitsUnaryRowSlice539 atoms (separatedRows539 atoms root) := by
  intro i a b source k present
  have direct := an_actual_unary_atom_is_a_reachability_step539 source
  cases a with
  | empty => cases present
  | named name =>
    obtain ⟨same,first⟩ := present
    have last := row_reach_transitive539 first direct
    cases b with
    | empty => exact False.elim (nonemptyPossible last)
    | named other => exact ⟨same,last⟩

theorem every_unary_row_slice_inclusion_is_exactly_reachability_or_forced_empty539
    (atoms : List (Atom Nat)) (a b : RowPoint539) :
    (∀ m, FitsUnaryRowSlice539 atoms m → Common.rowLe (rowPointUnder539 m a) (rowPointUnder539 m b)) ↔
      sealedRowEntails539 atoms a b := by
  classical
  constructor
  · intro yes
    by_cases same : a = .empty
    · exact .inl same
    by_cases forced : RowReach539 atoms a .empty
    · exact .inr (.inl forced)
    by_cases path : RowReach539 atoms a b
    · exact .inr (.inr path)
    have fit := a_distinguished_occurrence_realizes_every_reachable_named_row_unless_empty_is_reachable539 forced
    have before : rowPointUnder539 (separatedRows539 atoms a) a markerOccurrence539 := by
      cases a with
      | empty => exact False.elim (same rfl)
      | named _ => exact ⟨rfl,row_reach_reflexive539 _ _⟩
    have after := yes _ fit _ before
    have impossible : False := by
      cases b with
      | empty => exact after
      | named _ => exact path after.2
    exact False.elim impossible
  · intro evidence m fit
    rcases evidence with rfl | forced | path
    · exact Common.rowEmpty_le _
    · exact Common.rowLe_trans (a_row_reachability_path_is_valid_at_each_occurrence_in_every_slice_solution539 fit forced)
        (Common.rowEmpty_le _)
    · exact a_row_reachability_path_is_valid_at_each_occurrence_in_every_slice_solution539 fit path

theorem all_fits_of_the_unary_slice_agree_iff_both_inclusions_are_entailed539
    (atoms : List (Atom Nat)) (a b : RowPoint539) :
    (∀ m, FitsUnaryRowSlice539 atoms m → rowPointUnder539 m a = rowPointUnder539 m b) ↔
      sealedRowEntails539 atoms a b ∧ sealedRowEntails539 atoms b a := by
  constructor
  · intro eq
    refine ⟨(every_unary_row_slice_inclusion_is_exactly_reachability_or_forced_empty539 ..).mp ?_,
      (every_unary_row_slice_inclusion_is_exactly_reachability_or_forced_empty539 ..).mp ?_⟩
    · intro m fit; rw [eq m fit]; exact Common.rowLe_refl _
    · intro m fit; rw [eq m fit]; exact Common.rowLe_refl _
  · rintro ⟨left,right⟩ m fit
    exact Common.rowLe_antisymm
      ((every_unary_row_slice_inclusion_is_exactly_reachability_or_forced_empty539 ..).mpr left m fit)
      ((every_unary_row_slice_inclusion_is_exactly_reachability_or_forced_empty539 ..).mpr right m fit)

end Yulang.G21OriginalKind535
