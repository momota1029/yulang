import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Origins652
import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Roster652
import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Boundary652
import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Written652

namespace Yulang.Audit.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.RowFlowSchemes

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000


/-! The fixture's row-model data are exercised here as explicit terms.
The byte windows and complete reader/election probes are tested separately
by notes/design/i134-c652/Runtime.lean, not by unsafely forcing reduction
of the complete UTF-8 reader in a single kernel calculation. -/

def entrySite (row lo hi : Nat) : FileSite := ⟨"entry.yu",row,lo,hi⟩

def expected : ArgumentRead :=
  ⟨"relay","e","run","toss",.operation "flip" "coin",
   ⟨"finalized",.record "n" "loop" "prepared","view","packet"⟩,
   entrySite 20 1055 1104,entrySite 20 1097 1103,
   entrySite 14 855 857,entrySite 14 872 874,entrySite 17 959 964,entrySite 16 933 945,
   some (entrySite 15 888 892,entrySite 15 902 906)⟩

def pureExpected : ArgumentRead :=
  ⟨"relay","e","run","toss",.pure,
   ⟨"finalized",.record "n" "loop" "prepared","view","packet"⟩,
   entrySite 20 1047 1096,entrySite 20 1089 1095,
   entrySite 14 855 857,entrySite 14 872 874,entrySite 17 951 956,entrySite 16 933 937,none⟩

def expectedHead : HeadRead :=
  ⟨⟨.band,"Visit",.record "n" (.var "a"),"relay","effect"⟩,
    ⟨"rowgood.yu",0,0,41⟩,⟨"rowgood.yu",0,32,39⟩⟩

theorem original_lower_not_empty : expected.body.seed "flip" ∧ ¬ pureExpected.body.seed "flip" := by
  simp [expected,pureExpected,BodyRow.seed,BodyRow.lower]

theorem original_wider_head_valid :
    SourceRows expected.body (strictRows expected.body "other") ∧
      ¬ subRow ((strictRows expected.body "other").atSlot .head)
        ((strictRows expected.body "other").atSlot .argument) :=
  ⟨strict_rows_satisfy _ _,strict_rows_not_reverse _ "other" (by decide +kernel)⟩

theorem original_every_seed_compatible_scheme_instance (r : Rows) :
    SourceRows expected.body r ↔
    r.atSlot .seed = expected.body.seed ∧
      ∃ parameter, instantiate rowSetAlgebra (rowScheme expected expectedHead) parameter = r :=
  source_computed_scheme_exact expected expectedHead r

end Yulang.Audit.I134C652

#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.check_token_exact
#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.in_readsAt
#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.check_receipt_exact
#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.slot_index_injective
#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.declared_shape_mode
#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.source_generated_all_models
#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.source_computed_scheme_exact
#print axioms Yulang.Audit.I134C652.original_lower_not_empty
#print axioms Yulang.Audit.I134C652.original_wider_head_valid
#print axioms Yulang.Audit.I134C652.original_every_seed_compatible_scheme_instance

#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.position_key_injective
#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.distinct_original_binders
#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.roster_model_exact
#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.extend_actual_row_to_loaded_roster

#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.certified_slice_in_original

#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.read_head_checks_original_windows

#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.read_loaded_head_has_parent

#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.read_argument_checks_original_windows
#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.no_new_strict_value_return
#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.joint_rows_keep_every_value_model

#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.input_read_written_scope

#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.operation_source_exact
#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.call_written
#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.act_written
#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.operation_body_written
#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.checked_receipt_origin_and_all_models
