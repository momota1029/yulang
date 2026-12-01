import Yulang.GeneralDeclarativeI65I74G21AllOwnedDefinitionsSemantic538

set_option maxHeartbeats 16000000
set_option maxRecDepth 26000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open CommonNominalFullCarrier (Equivalent nominal Argument)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeLowerKnown321 (Alias)
open GeneralDeclarativeI65.I72.ObservationSyntax471 (isDefinedAt)
open CommonRoleGraphBisimulation (Relation Bisimulation checkBisimulation check_bisimulation_exact)

def writtenPrimary538 := [GeneralNominalCenteredHeadMatExpressions.Expr.variable 5,
  .variable 5,.variable 12,literalScalar536 .int]

def equalityAtOriginalSlots538 : Relation 5 := [(1,1),(2,2),(3,3),(4,4)]

theorem the_authored_primary_row_has_complete_typed_argument_alignment538 :
    OrderedFiniteAlignment537 mixedGraphTable537 primaryEdges537 writtenPrimary538 [2,1,3,4] := by
  have relation : checkBisimulation mixedGraphTable537.graph equalityAtOriginalSlots538 = true := by decide +kernel
  have operands : checkAlignedAlternatives537 mixedGraphTable537 equalityAtOriginalSlots538
      primaryEdges537 writtenPrimary538 [2,1,3,4] = true := by decide +kernel
  exact accepted_finite_alternative_alignment_keeps_every_ordered_child537
    ((check_bisimulation_exact ..).mp relation) operands

theorem actual_origin_with_the_alternate_covers_every_raw_row_of_its_first_class538 :
    coverAlignedDefinitionRows537 withUncoveredAlternative537.current.ordinary 1 (exactClass537 1)
      mixedGraphTable537 9 primaryEdges537 (.nominal 9 writtenPrimary538) [exactAltWire537] = true := by
  decide +kernel

theorem actual_alternate_fixture_has_a_typed_solution_and_every_real_owner_row_holds_in_every_solution538 :
    (∃ m, TypedGuardedFits538 fixtureSorted538 m) ∧
    ∀ (ordinal : Nat) (row : Equation),
      withUncoveredAlternative537.current.ordinary.equations[ordinal]? = some row →
      Alias withUncoveredAlternative537.current.ordinary 1 row.left →
      isDefinedAt row.left row = true →
      ∃ body, row.right = .nominal 9 body ∧ ScopedTypedBody538 mixedGraphTable537 0 9 primaryEdges537 body := by
  have native := native_table_checker_is_sound_and_complete_for_the_scoped_original_graph537.mp
    authored_mixed_recursive_nodes_are_closed_in_their_same_typed_table537
  refine ⟨⟨_,scoped_carrier_supplies_a_genuine_typed_model_of_every_closed_table538 native.1⟩,?_⟩
  exact covered_actual_ordinary_defining_rows_have_typed_interpretations_without_inventing_rows538
    native.1 native.2.1 rfl the_authored_primary_row_has_complete_typed_argument_alignment538
    actual_origin_with_the_alternate_covers_every_raw_row_of_its_first_class538

theorem the_same_raw_natural_decodes_to_distinct_value_and_effect_injections538
    (m : TypedVertexModel538 5) :
    decodeTypedOriginalOperand538 mixedGraphTable537 m .value (.variable 5) = some (.inl (m.values 1)) ∧
    decodeTypedOriginalOperand538 mixedGraphTable537 m .row (.variable 5) = some (.inr (m.effects 2)) ∧
    decodeTypedOriginalOperand538 mixedGraphTable537 m .row (literalScalar536 .int) = none := by
  have v : findTypedExport538 mixedGraphTable537 (.value 5) = some 1 := by decide +kernel
  have e : findTypedExport538 mixedGraphTable537 (.effectRow 5) = some 2 := by decide +kernel
  refine ⟨?_,?_,rfl⟩ <;> simp [decodeTypedOriginalOperand538,typedNameFor537,v,e,typedModelEdge538]

end Yulang.G21OriginalKind535.Actual.Cyclic537
