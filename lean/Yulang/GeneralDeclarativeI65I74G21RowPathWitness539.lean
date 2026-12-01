import Yulang.GeneralDeclarativeI65I74G21ActualRowFlow539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Model Fits)
open PresenceNormalForm (Atom)

structure RowHop539 where
  ordinal : Nat
  target : RowPoint539
  deriving DecidableEq, Repr

def checkRowPath539 (atoms : List (Atom Nat)) (start finish : RowPoint539) : List RowHop539 → Bool
  | [] => decide (start = finish)
  | step::rest => actualRowLeAt539 atoms step.ordinal start step.target &&
    checkRowPath539 atoms step.target finish rest

inductive ExactRowPath539 (atoms : List (Atom Nat)) :
    RowPoint539 → RowPoint539 → List RowHop539 → Prop where
  | nil (p : RowPoint539) : ExactRowPath539 atoms p p []
  | cons {start mid finish ord more} :
      atoms[ord]? = some (.rowLe start.term mid.term) →
      ExactRowPath539 atoms mid finish more →
      ExactRowPath539 atoms start finish (⟨ord,mid⟩::more)

theorem verified_row_paths_are_exact_traces_in_the_original_atom_list539
    {atoms : List (Atom Nat)} {start finish : RowPoint539} {wires : List RowHop539} :
    checkRowPath539 atoms start finish wires = true ↔ ExactRowPath539 atoms start finish wires := by
  induction wires generalizing start with
  | nil =>
    constructor
    · intro h; cases of_decide_eq_true h; exact .nil _
    · intro h; cases h; simp [checkRowPath539]
  | cons h t ih =>
    rcases h with ⟨atOrdinal,mid⟩
    constructor
    · intro ok
      obtain ⟨edge,rest⟩ := Bool.and_eq_true_iff.mp ok
      exact .cons (actual_row_inclusion_reads_the_original_ordinal539.mp edge) (ih.mp rest)
    · intro exact
      cases exact with
      | cons edge rest =>
        exact Bool.and_eq_true_iff.mpr
          ⟨actual_row_inclusion_reads_the_original_ordinal539.mpr edge,ih.mpr rest⟩

theorem every_checked_row_path_preserves_inclusion_in_every_fitted_model539
    {s : State} {start finish : RowPoint539} {trace : List RowHop539}
    (ready : checkRowPath539 (normalAtoms537 s) start finish trace = true)
    (m : Model) (fit : Fits s m) :
    Common.rowLe (start.eval m) (finish.eval m) := by
  have checked := verified_row_paths_are_exact_traces_in_the_original_atom_list539.mp ready
  clear ready
  induction checked with
  | nil p => exact Common.rowLe_refl _
  | cons edge _ tail =>
    exact Common.rowLe_trans
      (verified_original_row_edge_holds_in_every_old_fit539 (actual_row_inclusion_reads_the_original_ordinal539.mpr edge) m fit)
      tail

structure RowEqWire539 where
  forward : List RowHop539
  backward : List RowHop539
  deriving DecidableEq, Repr

def checkRowEquality539 (atoms : List (Atom Nat)) (start finish : RowPoint539) (w : RowEqWire539) : Bool :=
  checkRowPath539 atoms start finish w.forward && checkRowPath539 atoms finish start w.backward

theorem accepted_paired_row_paths_certify_equality_not_a_chosen_row_value539
    {s : State} {start finish : RowPoint539} {wire : RowEqWire539}
    (verified : checkRowEquality539 (normalAtoms537 s) start finish wire = true)
    (m : Model) (fit : Fits s m) :
    start.eval m = finish.eval m := by
  obtain ⟨forward,backward⟩ := Bool.and_eq_true_iff.mp verified
  exact Common.rowLe_antisymm
    (every_checked_row_path_preserves_inclusion_in_every_fitted_model539 forward m fit)
    (every_checked_row_path_preserves_inclusion_in_every_fitted_model539 backward m fit)

end Yulang.G21OriginalKind535
