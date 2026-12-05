import Lean
import Audit.I130C645Runtime

set_option maxHeartbeats 0

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modules := #[]
  let mut checked : Nat := 0
  let mut union := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!.toString
      if (mod.splitOn "I130").length > 1 then
        unless modules.contains mod do modules := modules.push mod
        checked := checked + 1
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "forbidden axiom {ax} in {mod}: {name}"
          unless union.contains ax do union := union.push ax
  unless modules.size == 12 do throwError "expected 11 I-130 project modules and the runtime"
  logInfo m!"PASS {checked} declarations in {modules.size} modules; allowed union {union}"
