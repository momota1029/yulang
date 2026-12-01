import Yulang.GeneralDeclarativeI65I74G08ExactLocalReport517

set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (byMode environment)
open GeneralNominalCenteredHeadMatExpressions (value)
open GeneralNominalMaterialization (Mode)
open CommonNominalFullCarrier (Ty Equivalent)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)

def wholePlainCaptureAt517 (tree : PlainTagTree517) (payload : Capture) (name : Nat) : Option Capture :=
  if name ∈ tree.binders then some payload else none

theorem no_capture_is_allocated_for_names_outside_the_actual_plain_group517
    (tree : PlainTagTree517) (payload : Capture) (name : Nat) :
    wholePlainCaptureAt517 tree payload name = none ↔ name ∉ tree.binders := by
  by_cases h : name ∈ tree.binders <;> simp [wholePlainCaptureAt517,h]

def wholePlainModelEnvironment517 (tree : PlainTagTree517) (payload : Capture)
    (m : I72.Model) (mode : Mode) (name : Nat) : Ty :=
  ((wholePlainCaptureAt517 tree payload name).map (fun c => environment m.assignment mode (byMode c mode))).getD .bottom

theorem the_same_literal_full_capture_is_read_in_each_original_model_mode517
    (tree : PlainTagTree517) (payload : Capture) (m : I72.Model) (mode : Mode) :
    Equivalent
      (value (wholePlainModelEnvironment517 tree payload m) mode (normalizedPlainPayloadCode517 tree))
      (environment m.assignment mode (byMode payload mode)) := by
  apply normalized_plain_payload_after_capturing_all_its_authored_names_is_the_whole_value517
  intro n seen
  simpa [wholePlainModelEnvironment517,wholePlainCaptureAt517,seen] using
    eqv_refl (environment m.assignment mode (byMode payload mode))

theorem checked_local_plain_merge_has_the_written_join_value_in_every_fit517
    {s q tag w} (a : ExactPlainWholeRead517 s q tag w)
    (m : I72.Model) (fit : Fits s m) :
    Equivalent
      (value (wholePlainModelEnvironment517 a.tree a.place.payload m) .actual
        (normalizedPlainPayloadCode517 a.tree))
      (.union (value (environment m.assignment) .actual a.place.first)
        (value (environment m.assignment) .actual a.place.second)) := by
  apply every_fit_sees_all_plain_binders_evaluate_to_the_written_join_without_adding_model_rows517 a m fit
  intro n inside
  simp [wholePlainModelEnvironment517,wholePlainCaptureAt517,inside,byMode,environment]
  rfl

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
