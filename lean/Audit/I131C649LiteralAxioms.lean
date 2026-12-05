import Lean
import Audit.I131C649LiteralApply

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
      if mod.startsWith "Audit.I131C649Literal" then
        unless modules.contains mod do modules := modules.push mod
        checked := checked + 1
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "unexpected axiom {ax} in {mod}: {name}"
  unless modules.size == 5 do throwError "unexpected literal certificate module set: {modules}"
  logInfo m!"PASS {checked} literal-certificate declarations in {modules.size} modules; only standard axioms"
