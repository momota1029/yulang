import Yulang.GeneralDeclarativeI65I74I107OriginalDeepValueLeaves555

namespace Yulang.I107FixedGoals550.OriginalCapture35Fixture555

open GeneralDeclarativeI65 (Binding Fits Model)
open GeneralDeclarativeWhere319 (Capture)
open Core.PresenceGeneration (TyTerm)
open CommonNominalFullCarrier (Subtype)
open CommonNominalFullDemand (producerLe_iff_probe ProbeAt ProbeStep MaskedProbeStep Environment ProducerLe)
open Yulang.G20OriginalEnd534.ActualRawThree
open OriginalSlotOrder554 (orderedWindowSlots554)
open OriginalSharedPackets554 (oneCentre554)

def actualLeafTape555 : List Binding :=
  (leaves false ++ leaves false) ++ (leaves true ++ leaves true)

theorem the_real_nested_binder_uses_the_authored_centre35_in_all_fitting_models555
    (m : Model) (fit : Fits s m) :
    ∀ k l u, Binding.value k l u ∈ actualLeafTape555 →
      OccupiesOrdinarySpan552 m.assignment l u (.var 35) := by
  have physical : HasWrittenCentreBounds555 s gap := by unfold HasWrittenCentreBounds555; decide +kernel
  exact actual_deep_value_leaves_all_use_the_recorded_centre_of_their_binder555 readOuter
    (fun _ _ _ _ => physical) m fit

theorem each_written_side_of_the_original_binder_has_centre35_in_its_window555
    (right : Bool) (m : Model) (fit : Fits s m) :
    OccupiesOrdinarySpan552 m.assignment (.var (loSlot right)) (.var (hiSlot right)) (.var 35) := by
  apply the_real_nested_binder_uses_the_authored_centre35_in_all_fitting_models555 m fit 8
  cases right <;> simp [actualLeafTape555, leaves, bindAt]

theorem the_actual_ordinary_centre35_does_not_need_a_separate_native_syntax_entry555 :
    Fits s fitModel ∧ fitModel.nativeSyntax 35 = none ∧
    (∀ b : Bool, OccupiesOrdinarySpan552 fitModel.assignment (.var (loSlot b)) (.var (hiSlot b)) (.var 35)) := by
  have fit := current_three_level_sample_has_a_fitting_model_and_no_native_center.1
  exact ⟨fit,rfl,fun b => each_written_side_of_the_original_binder_has_centre35_in_its_window555 b fitModel fit⟩

private theorem nominal90_not_below_bottom555 : ¬ Subtype (.nominal 90 []) .bottom := by
  intro h
  let env : Environment Common.Row := ⟨fun _ => .bottom,fun _ => []⟩
  have h' : ProducerLe Common.rowLe (.nominal 90 []) .bottom := h 0
  have bad := (producerLe_iff_probe _ _).mp h' 0 env (.role 0) (by simp [ProbeAt,ProbeStep,MaskedProbeStep])
  simp [ProbeAt,ProbeStep,MaskedProbeStep,env] at bad

theorem variable31_and_the_recorded35_both_fit_but_are_not_mutually_subtypes555 :
    Fits s fitModel ∧
    (∀ b : Bool, OccupiesOrdinarySpan552 fitModel.assignment (.var (loSlot b)) (.var (hiSlot b)) (.var 31)) ∧
    (∀ b : Bool, OccupiesOrdinarySpan552 fitModel.assignment (.var (loSlot b)) (.var (hiSlot b)) (.var 35)) ∧
    ¬ Subtype (OrdinaryTyAt552 fitModel.assignment (.var 35)) (OrdinaryTyAt552 fitModel.assignment (.var 31)) := by
  obtain ⟨fit,_,recorded⟩ := the_actual_ordinary_centre35_does_not_need_a_separate_native_syntax_entry555
  have alt := OriginalCentreWitness554.the_original_ordinary_variable31_itself_fits_both_reordered_columns554.2
  refine ⟨fit,?_,recorded,?_⟩
  · intro b
    have ans := alt (0 : Fin 2)
    exact ans (.var (loSlot b),.var (hiSlot b)) (by
      cases b <;> simp [orderedWindowSlots554,OriginalOrdinaryBlock553.realWindows553])
  · exact nominal90_not_below_bottom555

end Yulang.I107FixedGoals550.OriginalCapture35Fixture555
