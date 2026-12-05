import Lean
import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Alignment648
import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Frames648
import Yulang.GeneralDeclarativeI65I74SurfaceA2I131UseFrames648
import Audit.I131C648SourceInstances

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

#print axioms original_blocks_exact
#print axioms direct_mod_exact
#print axioms direct_child_exact
#print axioms direct_use_exact
#print axioms direct_entry_exact
#print axioms intro_exact
#print axioms all_exports_exact
#print axioms scope_rows_exact
#print axioms scope_guards_exact
#print axioms pack_entry_exact
#print axioms prepare_entry_exact
#print axioms block_window_exact
#print axioms packed_window_exact
#print axioms original_site_exact
#print axioms subwindow_after_prefix648
#print axioms projected_child_segments648
#print axioms role_trace_exact
#print axioms upper_trace_exact
#print axioms traced_answer_exact
#print axioms pilot_reassemble
#print axioms frozen_reverse648
#print axioms scoped_impl_original
#print axioms scoped_enum_original
#print axioms projected_block_origin648
#print axioms each_projected_block_subwindow648
#print axioms trace_exists_from_alignment648
#print axioms frozen_follows_from_alignment648
#print axioms clean_partition_unique648
#print axioms prefix_sum_of_matching_text648
#print axioms physical_ports_after_partition648
#print axioms role_leaf_aligned_after_partition648
#print axioms inherited_role_identified_parts648
#print axioms run635_written_binding_site648
#print axioms role_binding_aligned_after_partition648
#print axioms nested_old_written648
#print axioms direct_old_written648
#print axioms apply_nested_prepared648
#print axioms apply_direct_prepared648

set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext,``Classical.choice,``Quot.sound]
  let mut modules := #[]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!.toString
      if (mod.splitOn "I131").length > 1 then
        unless modules.contains mod do modules := modules.push mod
        checked := checked + 1
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "unexpected axiom {ax} in {mod}: {name}"
  unless modules.size == 10 do throwError "expected nine I-131 project modules and one source instance module, got {modules}"
  logInfo m!"PASS {checked} declarations in {modules.size} modules; only standard axioms"
