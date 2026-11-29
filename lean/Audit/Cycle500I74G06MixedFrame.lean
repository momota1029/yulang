import Yulang.GeneralDeclarativeI65I74G06MixedFrameFixture500

set_option maxHeartbeats 17000000
namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498.Fixture500

theorem original_mixed_frame_passes_concrete_g06_before_and_after_completion500 :
    run500 .none false false = true ∧ run500 .none false true = false ∧
    run500 .none true true = true ∧ run500 .none true false = false := by decide +kernel

private theorem badIssuerHead500 :
    checkG06OriginalMixedHeadList499 (site500 .issuer) headList500 = false := by decide +kernel

private theorem badCrossHead500 :
    checkG06OriginalMixedHeadList499 (site500 .cross) headList500 = false := by decide +kernel

private theorem badBindingHead500 :
    checkG06OriginalMixedHeadList499 (site500 .bind) headList500 = false := by decide +kernel

private theorem failureOfNativeHead500 (alter : Perturbation500) (released ready : Bool)
    (bad : checkG06OriginalMixedHeadList499 (site500 alter) headList500 = false) :
    run500 alter released ready = false := by
  have head := g06_mixed_list_codec_round_trip499 headList500 [] (encodeG06MixedList499 headList500).length
    (Nat.le_refl _)
  simp only [List.append_nil] at head
  have badCorr : checkG06ExactCorrelationNat499 (site500 alter) packet500.localData = false := by
    simp [packet500,checkG06ExactCorrelationNat499,checkG06SourcePacket499,
      original_g06_packet_replays_exactly_both_subtokens499,checkG06OriginalMixedHeadNat499,head,bad]
  have got : receipt500 alter packet500.original = some (site500 alter) := rfl
  cases ready <;>
    simp only [run500,checkG06ConcreteEnvelope499,checkG06DispatchEnvelope499,checkG06LocalWire498,
      checkG06NamedAvailability498, Bool.false_eq_true, ite_false,ite_true,got,badCorr]
  all_goals split <;> simp_all

theorem original_mixed_frame_rejects_wrong_issuer_cross_and_native_binding500 :
    run500 .issuer false false = false ∧ run500 .issuer true true = false ∧
    run500 .cross false false = false ∧ run500 .cross true true = false ∧
    run500 .bind false false = false ∧ run500 .bind true true = false :=
  ⟨failureOfNativeHead500 .issuer false false badIssuerHead500,
   failureOfNativeHead500 .issuer true true badIssuerHead500,
   failureOfNativeHead500 .cross false false badCrossHead500,
   failureOfNativeHead500 .cross true true badCrossHead500,
   failureOfNativeHead500 .bind false false badBindingHead500,
   failureOfNativeHead500 .bind true true badBindingHead500⟩

theorem each_rejection_keeps_the_same_original_where_and_report_key500 :
    (site500 .issuer).key = (site500 .none).key ∧
    (site500 .cross).key = (site500 .none).key ∧
    (site500 .bind).key = (site500 .none).key ∧
    checkG06OriginalWhereNat499 (site500 .none) (encodeG06WhereList499 whereList500) = true ∧
    checkG06OriginalWhereNat499 (site500 .issuer) (encodeG06WhereList499 whereList500) = true ∧
    checkG06OriginalWhereNat499 (site500 .cross) (encodeG06WhereList499 whereList500) = true ∧
    checkG06OriginalWhereNat499 (site500 .bind) (encodeG06WhereList499 whereList500) = true := by
  decide +kernel

theorem independent_native_window_and_binding_fail_at_different_boundaries500 :
    (readG06NativeSourcePair499 (example500 .issuer).old.state.core rootNative500 nativeHead500 3 4).isSome = false ∧
    (readG06NativeSourcePair499 (example500 .cross).old.state.core rootNative500 nativeHead500 3 4).isSome = true ∧
    checkG06ModeWindow499 (example500 .cross).old.state.core rootNative500 nativeHead500 3 4 = false ∧
    checkG06Deep499 (example500 .cross).old.state.core capture500 8 false
      (GeneralDeclarationPatterns.normalize nativeHead500) lowerNative500 upperNative500 = true ∧
    checkG06ModeWindow499 (example500 .bind).old.state.core rootNative500 nativeHead500 3 4 = true ∧
    checkG06Deep499 (example500 .bind).old.state.core capture500 8 false
      (GeneralDeclarationPatterns.normalize nativeHead500) lowerNative500 upperNative500 = false := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

#print axioms original_mixed_frame_passes_concrete_g06_before_and_after_completion500
#print axioms original_mixed_frame_rejects_wrong_issuer_cross_and_native_binding500
#print axioms each_rejection_keeps_the_same_original_where_and_report_key500
#print axioms independent_native_window_and_binding_fail_at_different_boundaries500

end Yulang.GeneralDeclarativeI65.I72.G06Scope498.Fixture500
