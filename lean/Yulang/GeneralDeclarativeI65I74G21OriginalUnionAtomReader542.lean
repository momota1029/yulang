import Yulang.CorePresenceGenerationModel
import Yulang.PresenceNormalForm

namespace Yulang.G21OriginalKind535
open PresenceNormalForm (Atom)
open Core.PresenceGeneration (RowTerm)

def sourceUnionAtom542 (c : (RowTerm Nat × RowTerm Nat)) : Atom Nat := .rowLe c.1 c.2

def readOriginalUnionAtoms542 : List (Atom Nat) → Option (List (RowTerm Nat × RowTerm Nat))
  | [] => some []
  | .rowLe a b :: rest => (readOriginalUnionAtoms542 rest).map ((a,b) :: ·)
  | _ => none

theorem reading_original_row_atoms_is_exactly_writing_them_back542
    (atoms : List (Atom Nat)) (cs : List (RowTerm Nat × RowTerm Nat)) :
    readOriginalUnionAtoms542 atoms = some cs ↔ atoms = cs.map sourceUnionAtom542 := by
  induction atoms generalizing cs with
  | nil =>
    cases cs <;> simp [readOriginalUnionAtoms542]
  | cons atom tail ih =>
    cases cs with
    | nil => cases atom <;> simp [readOriginalUnionAtoms542,Option.map_eq_some_iff]
    | cons c cs =>
      rcases c with ⟨a,b⟩
      cases atom <;> simp [readOriginalUnionAtoms542,sourceUnionAtom542,Option.map_eq_some_iff,ih]
      exact and_comm

end Yulang.G21OriginalKind535
