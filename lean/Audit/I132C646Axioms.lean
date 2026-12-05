import Lean
import Audit.I132C646Runtime

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open I125Upper643

#print axioms role_decl_splice646
#print axioms role_token_from_decl646
#print axioms role_child_impl_written646
#print axioms role_child_holder_written646
#print axioms role_leaf_type646
#print axioms role_leaf_body646
#print axioms role_leaf_written646
#print axioms run635_producer646
#print axioms public_role_physical646
#print axioms written_role_origins646
#print axioms lift_known_answer646
#print axioms scoped_role_forward646
#print axioms scoped_role_reverse646
#print axioms scoped_known_original_role_holds646
#print axioms preserved_reports646
#print axioms checked_role_public_bytes646
#print axioms accepted_role_wire_unique646
#print axioms late_role_canonical646
#print axioms late_producer_written646
#print axioms late_role_authored646
#print axioms late_role_source_written646
#print axioms late_role_both_ways646
#print axioms apply_fixed646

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
      if (mod.splitOn "I132").length > 1 then
        unless modules.contains mod do modules := modules.push mod
        checked := checked + 1
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "unexpected axiom {ax} in {mod}: {name}"
  unless modules.size == 9 do throwError "expected seven I-132 project modules and two applied modules"
  logInfo m!"PASS {checked} declarations in {modules.size} modules; only standard axioms"
