import Yulang.GeneralDeclarativeI65I74G21ActualRequiredDesugaring541
import Yulang.GeneralDeclarativeI65I74G21LiteralValueSyntax541
import Yulang.GeneralDeclarativeI65I74G21UnionRowBooleanProjection541
import Yulang.PresenceNormalForm

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (TyTerm RowTerm)
open PresenceNormalForm (Atom All)

def verifiedLiteralTypeTautology543 (a b : TyTerm Nat) : Bool :=
  sameWrittenValue541 (desugarRequiredValue541 a) (desugarRequiredValue541 b)

theorem a_verified_literal_type_tautology_preserves_the_same_actual_value_under_every_assignment543
    {a b : TyTerm Nat} (check : verifiedLiteralTypeTautology543 a b = true)
    (m : AuthoredAssignment541) :
    a.eval CommonNominalFullCarrier.model m = b.eval CommonNominalFullCarrier.model m := by
  have same := (same_written_value_checks_literal_source_identity_not_semantic_inclusion541
    (desugarRequiredValue541 a) (desugarRequiredValue541 b)).mp check
  rw [← required_desugaring_preserves_literal_evaluation_in_the_actual_full_carrier541 m a,
    ← required_desugaring_preserves_literal_evaluation_in_the_actual_full_carrier541 m b, same]

theorem every_erased_value_atom_is_a_verified_theorem_of_the_original_model543
    {a b : TyTerm Nat} (check : verifiedLiteralTypeTautology543 a b = true)
    (m : AuthoredAssignment541) :
    (Atom.tyLe a b).Holds CommonNominalFullCarrier.model m := by
  change CommonNominalFullCarrier.Subtype (a.eval CommonNominalFullCarrier.model m)
    (b.eval CommonNominalFullCarrier.model m)
  rw [a_verified_literal_type_tautology_preserves_the_same_actual_value_under_every_assignment543 check m]
  exact CommonNominalFullCarrier.subtype_refl _

def readUnionAtomsWithLiteralTautologies543 : List (Atom Nat) → Option (List UnionRowConstraint541)
  | [] => some []
  | .rowLe a b :: rest => (readUnionAtomsWithLiteralTautologies543 rest).map ((a,b) :: ·)
  | .tyLe a b :: rest =>
    if verifiedLiteralTypeTautology543 a b then readUnionAtomsWithLiteralTautologies543 rest
    else none

private theorem allAtomsCons543 (m : AuthoredAssignment541) (a : Atom Nat) (as : List (Atom Nat)) :
    All CommonNominalFullCarrier.model m (a::as) ↔
      a.Holds CommonNominalFullCarrier.model m ∧ All CommonNominalFullCarrier.model m as := by
  constructor
  · intro h
    exact ⟨h a (List.Mem.head _),fun t ht => h t (List.Mem.tail _ ht)⟩
  · rintro ⟨h,tail⟩ t ht
    rcases List.mem_cons.mp ht with rfl | member
    · exact h
    · exact tail t member

theorem every_supported_original_atom_list_is_exactly_its_retained_union_constraints543
    {atoms : List (Atom Nat)} {cs : List UnionRowConstraint541}
    (read : readUnionAtomsWithLiteralTautologies543 atoms = some cs) (m : AuthoredAssignment541) :
    All CommonNominalFullCarrier.model m atoms ↔ ModelsActualUnionSlice541 cs m := by
  induction atoms generalizing cs with
  | nil =>
    cases Option.some.inj read
    simp [ModelsActualUnionSlice541, All]
  | cons head rest ih =>
    cases head with
    | rowLe a b =>
      obtain ⟨r,tail,finish⟩ := Option.map_eq_some_iff.mp read
      cases finish
      have head :
          ModelsActualUnionSlice541 ((a,b)::r) m ↔
          Common.rowLe (a.eval CommonNominalFullCarrier.model m)
            (b.eval CommonNominalFullCarrier.model m) ∧ ModelsActualUnionSlice541 r m := by
        constructor
        · intro all
          exact ⟨all _ (List.Mem.head _),fun v hm => all v (List.Mem.tail _ hm)⟩
        · rintro ⟨first,all⟩ v hm
          rcases List.mem_cons.mp hm with eq|member
          · cases eq
            exact first
          · exact all v member
      rw [head,← ih tail]
      exact allAtomsCons543 _ _ _
    | tyLe a b =>
      by_cases good : verifiedLiteralTypeTautology543 a b = true
      · have tail : readUnionAtomsWithLiteralTautologies543 rest = some cs := by
          simpa only [readUnionAtomsWithLiteralTautologies543,ite_eq_left good] using read
        rw [allAtomsCons543, ih tail]
        exact ⟨And.right,fun r => ⟨every_erased_value_atom_is_a_verified_theorem_of_the_original_model543 good m,r⟩⟩
      · simp [readUnionAtomsWithLiteralTautologies543,good] at read

theorem a_literal_required_alias_is_erased_but_int_union_int_is_not_proved_by_this_guard543 :
    verifiedLiteralTypeTautology543 (.required 19 (.base .int)) (.record 19 (.base .int) .emptyRecord) = true ∧
    verifiedLiteralTypeTautology543 (.base .int) (.union (.base .int) (.base .int)) = false := by decide

end Yulang.G21OriginalKind535
