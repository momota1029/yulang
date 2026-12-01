import Yulang.GeneralDeclarativeI65I74G21FullTypedObservation537

set_option maxRecDepth 23000
set_option maxHeartbeats 10000000
namespace Yulang.G21OriginalKind535.Actual

def authoredFull537 :=
  readFullNativeObservation537 inlineState536 q ok Fixture.complete inlinePositions536 0

theorem original_mixed_nominal_keeps_kind_tags_of_both_uninspected_and_rigid_children537 :
    authoredFull537.map (fun f => f.args.map (fun a => (a.typed.ordinal,a.typed.parameter.kind))) =
      some [(0,.row),(1,.value),(2,.row),(3,.value)] ∧
    (authoredFull537.map fun f => f.args.map (fun a => a.typed.parameter.variance)) =
      some [.covariant,.unused,.unused,.invariant] ∧
    (authoredFull537.map fun f => f.args.map ObservedOperand537.query) =
      some [.variable 6,.variable 10,.variable 11,literalScalar536 .int] ∧
    (authoredFull537.map fun f => f.args.map ObservedOperand537.carrier) =
      some [.variable 5,.variable 11,.variable 12,literalScalar536 .int] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem complete_local_observation_never_accepts_a_reordered_or_truncated_tape537 :
    readFullNativeObservation537 inlineState536 q ok Fixture.complete.reverse inlinePositions536 0 = none ∧
    readFullNativeObservation537 inlineState536 q ok (Fixture.complete.take 3) inlinePositions536 0 = none ∧
    readFullNativeObservation537 inlineState536 q {ok with candidateOrdinal := 8}
      Fixture.complete inlinePositions536 0 = none := by
  exact ⟨rfl,rfl,rfl⟩

end Yulang.G21OriginalKind535.Actual

#print axioms Yulang.G21OriginalKind535.observed_operand_replay_iff_both_typed_endpoints_and_both_original_children537
#print axioms Yulang.G21OriginalKind535.full_native_observation_is_exact_without_dropping_any_original_slot537
#print axioms Yulang.G21OriginalKind535.every_read_observation_keeps_the_complete_authored_arity_and_order537
#print axioms Yulang.G21OriginalKind535.Actual.original_mixed_nominal_keeps_kind_tags_of_both_uninspected_and_rigid_children537
#print axioms Yulang.G21OriginalKind535.Actual.complete_local_observation_never_accepts_a_reordered_or_truncated_tape537
