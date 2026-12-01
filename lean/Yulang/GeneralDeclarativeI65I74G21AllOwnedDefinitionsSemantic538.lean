import Yulang.GeneralDeclarativeI65I74G21TypedAlternativeSemantic538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind)
open CommonNominalFullCarrier (Equivalent nominal)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeLowerKnown321 (Alias)
open GeneralDeclarativeI65.I72.ObservationRawAlias471 (ClassWire)
open GeneralDeclarativeI65.I72.ObservationSyntax471 (isDefinedAt)

def ScopedTypedBody538 (table : GraphTable537 n) (parent : Fin n) (key : Nat)
    (edges : List (Kind × Fin n)) (written : List Expr) : Prop :=
  ∀ m, TypedGuardedFits538 (fun i => (table i).label) m →
    ∃ args, decodeTypedOriginalArgs538 table m (edges.map Prod.fst) written = some args ∧
      Equivalent (m.values parent) (nominal key args)

theorem primary_form_with_exact_typed_alignment_holds_in_all_scoped_models538
    {table : GraphTable537 n} (closed : ExactSortedClosure537 (fun i => (table i).label))
    (unique : UniqueTypedExports538 table) {parent : Fin n} {key edges written targets}
    (shape : (table parent).label = .nominal key edges)
    (same : OrderedFiniteAlignment537 table edges written targets) :
    ScopedTypedBody538 table parent key edges written := by
  intro model fits
  have closure := closed parent
  change completeSortedNode537 (fun i => (table i).label) (table parent).label at closure
  rw [shape] at closure
  obtain ⟨args,read,meaning⟩ :=
    aligned_original_alternative_recovers_each_written_argument_in_every_typed_solution538
      closed unique fits same closure
  have witness := fits parent
  change (match (table parent).label with
    | .unresolved _ => False
    | .ground (.valueBase b) => Equivalent (model.values parent) (.base b)
    | .ground .emptyEffect => model.effects parent = Common.rowEmpty
    | .nominal tag xs => Equivalent (model.values parent) (nominal tag (xs.map (typedModelEdge538 model)))) at witness
  rw [shape] at witness
  exact ⟨args,read,typed_equivalence_is_transitive538 witness
    (source_ordered_equivalent_arguments_entail_equivalent_nominal_values538 key meaning)⟩

theorem covered_actual_ordinary_defining_rows_have_typed_interpretations_without_inventing_rows538
    {table : GraphTable537 n} (closed : ExactSortedClosure537 (fun i => (table i).label))
    (unique : UniqueTypedExports538 table) {parent : Fin n} {key edges written targets}
    (shape : (table parent).label = .nominal key edges)
    (primary : OrderedFiniteAlignment537 table edges written targets)
    {raw : Raw537} {name : Nat} {cls : ClassWire} {proofs : List (AlternativeWire537 n)}
    (verified : coverAlignedDefinitionRows537 raw name cls table key edges (.nominal key written) proofs = true) :
    ∀ (ordinal : Nat) (row : Equation), raw.equations[ordinal]? = some row →
      Alias raw name row.left → isDefinedAt row.left row = true →
      ∃ body, row.right = .nominal key body ∧ ScopedTypedBody538 table parent key edges body := by
  intro ordinal row exact linked defined
  have branches := aligned_coverage_accounts_for_every_actual_raw_ordinal537 verified ordinal row exact linked defined
  rcases branches with literal|⟨_,_,_,body,syntaxRead,aligned⟩
  · exact ⟨written,literal,primary_form_with_exact_typed_alignment_holds_in_all_scoped_models538 closed unique shape primary⟩
  · exact ⟨body,syntaxRead,primary_form_with_exact_typed_alignment_holds_in_all_scoped_models538 closed unique shape aligned⟩

end Yulang.G21OriginalKind535
