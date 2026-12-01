import Yulang.GeneralDeclarativeI65I74G21ValueRowIndependence543

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open PresenceNormalForm (Atom All)
open Core.PresenceGeneration (TyTerm RowTerm)

def retainedIndependentValueAtom543 : Atom Nat → Prop
  | .tyLe a b => valueHasNoWrittenRowVariables543 a = true ∧ valueHasNoWrittenRowVariables543 b = true
  | .rowLe .. => False

def exactValueRowSplit543 : List (Atom Nat) → Option (List UnionRowConstraint541 × List (Atom Nat))
  | [] => some ([],[])
  | .rowLe a b :: tail => (exactValueRowSplit543 tail).map (fun r => ((a,b)::r.1,r.2))
  | .tyLe a b :: tail =>
    if verifiedLiteralTypeTautology543 a b then exactValueRowSplit543 tail
    else if valueHasNoWrittenRowVariables543 a && valueHasNoWrittenRowVariables543 b then
      (exactValueRowSplit543 tail).map (fun r => (r.1,.tyLe a b::r.2))
    else none

private theorem ordinaryCons543 (m : AuthoredAssignment541) (atom : Atom Nat) (tail : List (Atom Nat)) :
    All CommonNominalFullCarrier.model m (atom::tail) ↔
      atom.Holds CommonNominalFullCarrier.model m ∧ All CommonNominalFullCarrier.model m tail := by
  constructor
  · intro h
    exact ⟨h _ (List.Mem.head _),fun a found => h a (List.Mem.tail _ found)⟩
  · rintro ⟨h,t⟩ a found
    rcases List.mem_cons.mp found with rfl | other
    · exact h
    · exact t a other

private theorem sliceCons543 (m : AuthoredAssignment541) (a b : RowTerm Nat) (cs : List UnionRowConstraint541) :
    ModelsActualUnionSlice541 ((a,b)::cs) m ↔
      (Atom.rowLe a b).Holds CommonNominalFullCarrier.model m ∧ ModelsActualUnionSlice541 cs m := by
  constructor
  · intro h
    exact ⟨h _ (List.Mem.head _),fun r found => h r (List.Mem.tail _ found)⟩
  · rintro ⟨h,t⟩ r found
    rcases List.mem_cons.mp found with rfl | other
    · exact h
    · exact t r other

theorem accepted_split_preserves_original_atom_semantics_and_keeps_only_independent_values543
    {atoms : List (Atom Nat)} {rows : List UnionRowConstraint541} {values : List (Atom Nat)}
    (read : exactValueRowSplit543 atoms = some (rows,values)) :
    (∀ m : AuthoredAssignment541, All CommonNominalFullCarrier.model m atoms ↔
      All CommonNominalFullCarrier.model m values ∧ ModelsActualUnionSlice541 rows m) ∧
    (∀ atom ∈ values, retainedIndependentValueAtom543 atom) := by
  induction atoms generalizing rows values with
  | nil =>
    cases Option.some.inj read
    exact ⟨fun m => by simp [All,ModelsActualUnionSlice541],fun a bad => by cases bad⟩
  | cons a tail ih =>
    cases a with
    | rowLe first last =>
      obtain ⟨⟨r,v⟩,previous,eq⟩ := Option.map_eq_some_iff.mp read
      cases eq
      obtain ⟨old,good⟩ := ih previous
      refine ⟨fun m => ?_,good⟩
      rw [ordinaryCons543,sliceCons543,old m]
      exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩
    | tyLe first last =>
      by_cases erased : verifiedLiteralTypeTautology543 first last = true
      · have oldRead : exactValueRowSplit543 tail = some (rows,values) := by
          simpa only [exactValueRowSplit543,ite_eq_left erased] using read
        obtain ⟨old,good⟩ := ih oldRead
        refine ⟨fun m => ?_,good⟩
        rw [ordinaryCons543,old m]
        exact ⟨And.right,fun rest => ⟨every_erased_value_atom_is_a_verified_theorem_of_the_original_model543
          erased m,rest⟩⟩
      · by_cases kept : (valueHasNoWrittenRowVariables543 first && valueHasNoWrittenRowVariables543 last) = true
        · have step := read
          simp only [exactValueRowSplit543,ite_eq_right erased,ite_eq_left kept] at step
          obtain ⟨⟨r,v⟩,previous,eq⟩ := Option.map_eq_some_iff.mp step
          cases eq
          obtain ⟨old,good⟩ := ih previous
          refine ⟨fun m => ?_,?_⟩
          · rw [ordinaryCons543,old m,ordinaryCons543]
            exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
          · intro atom member
            rcases List.mem_cons.mp member with rfl | there
            · simpa only [retainedIndependentValueAtom543,Bool.and_eq_true] using kept
            · exact good atom there
        · simp [exactValueRowSplit543,erased,kept] at read

theorem every_kept_value_atom_survives_any_row_replacement_with_the_same_actual_values543
    {atom : Atom Nat} (independent : retainedIndependentValueAtom543 atom)
    (a b : AuthoredAssignment541) (same : ∀ n, (a n).1 = (b n).1) :
    atom.Holds CommonNominalFullCarrier.model a ↔ atom.Holds CommonNominalFullCarrier.model b := by
  cases atom with
  | rowLe first last => cases independent
  | tyLe first last =>
    change CommonNominalFullCarrier.Subtype (first.eval CommonNominalFullCarrier.model a)
      (last.eval CommonNominalFullCarrier.model a) ↔ CommonNominalFullCarrier.Subtype
      (first.eval CommonNominalFullCarrier.model b) (last.eval CommonNominalFullCarrier.model b)
    rw [a_value_atom_without_written_row_variables_is_invariant_under_row_replacement543 _ _ same _ independent.1,
      a_value_atom_without_written_row_variables_is_invariant_under_row_replacement543 _ _ same _ independent.2]

end Yulang.G21OriginalKind535
