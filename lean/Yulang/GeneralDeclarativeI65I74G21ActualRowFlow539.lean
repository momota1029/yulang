import Yulang.GeneralDeclarativeI65I74G21NestedIgnoredTraceFixture538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Model Fits)
open PresenceNormalForm (Atom)
open Core.PresenceGeneration (RowTerm)

inductive RowPoint539 where
  | empty
  | named (name : Nat)
  deriving DecidableEq, Repr

def RowPoint539.term : RowPoint539 → RowTerm Nat
  | .empty => .empty
  | .named n => .var n

def RowPoint539.eval (m : Model) : RowPoint539 → Common.Row
  | .empty => Common.rowEmpty
  | .named n => (m.assignment n).2

def readRowPoint539 : RowTerm Nat → Option RowPoint539
  | .empty => some .empty
  | .var n => some (.named n)
  | _ => none

theorem read_ordinary_row_point_is_exact_and_does_not_flatten_joins539
    {x : RowTerm Nat} {p : RowPoint539} :
    readRowPoint539 x = some p ↔ x = p.term := by
  constructor
  · intro h
    cases x with
    | var n => cases Option.some.inj h; rfl
    | empty => cases Option.some.inj h; rfl
    | join a b => cases h
  · rintro rfl
    cases p <;> rfl

def readActualRowAtom539 : Atom Nat → Option (RowPoint539 × RowPoint539)
  | .rowLe a b => do
    let x ← readRowPoint539 a
    let y ← readRowPoint539 b
    pure (x,y)
  | _ => none

theorem read_row_atom_preserves_direction_kind_and_full_point_shape539
    {a : Atom Nat} {x y : RowPoint539} :
    readActualRowAtom539 a = some (x,y) ↔ a = .rowLe x.term y.term := by
  constructor
  · intro ok
    cases a with
    | tyLe _ _ => cases ok
    | rowLe a b =>
      unfold readActualRowAtom539 at ok
      obtain ⟨p,first,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨q,last,final⟩ := Option.bind_eq_some_iff.mp rest
      cases Option.some.inj final
      rw [read_ordinary_row_point_is_exact_and_does_not_flatten_joins539.mp first,
          read_ordinary_row_point_is_exact_and_does_not_flatten_joins539.mp last]
  · rintro rfl
    cases x <;> cases y <;> rfl

def actualRowLeAt539 (atoms : List (Atom Nat)) (ordinal : Nat) (x y : RowPoint539) : Bool :=
  decide (atoms[ordinal]?.bind readActualRowAtom539 = some (x,y))

theorem actual_row_inclusion_reads_the_original_ordinal539
    {atoms : List (Atom Nat)} {ord : Nat} {x y : RowPoint539} :
    actualRowLeAt539 atoms ord x y = true ↔ atoms[ord]? = some (.rowLe x.term y.term) := by
  constructor
  · intro h
    obtain ⟨a,there,read⟩ := Option.bind_eq_some_iff.mp (of_decide_eq_true h)
    exact there.trans (congrArg some (read_row_atom_preserves_direction_kind_and_full_point_shape539.mp read))
  · intro h
    simp [actualRowLeAt539,h,read_row_atom_preserves_direction_kind_and_full_point_shape539.mpr rfl]

theorem verified_original_row_edge_holds_in_every_old_fit539
    {s : State} {ord : Nat} {x y : RowPoint539}
    (edge : actualRowLeAt539 (normalAtoms537 s) ord x y = true) (m : Model) (fit : Fits s m) :
    Common.rowLe (x.eval m) (y.eval m) := by
  have existsAtom := actual_row_inclusion_reads_the_original_ordinal539.mp edge
  have h := fit.1.1.1.1 _ (List.mem_of_getElem? existsAtom)
  cases x <;> cases y <;> exact h

end Yulang.G21OriginalKind535
