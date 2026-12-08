import Lean
import Goal.Impl
import Goal.Main
import Goal.ProjectionGraph

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ExecutableAuditC711

open Lean

/- I-148 permits classical proofs elsewhere but excludes choice and
unproved obligations from the *transitive* dependencies of inference.
Being compiled or lacking a `noncomputable` annotation is not sufficient. -/
run_cmd do
  let declarations := [`Yulang.Goal.Impl.infer,`Yulang.Goal.ProjectionGraph.propose]
  for name in declarations do
    unless !(Lean.isNoncomputable (← getEnv) name) do
      throwError "executable audit: {name} is noncomputable"
    let axioms ← collectAxioms name
    let forbidden := axioms.filter (fun a => a != `propext && a != `Quot.sound)
    unless forbidden.isEmpty do
      throwError "executable audit: {name} has forbidden transitive axioms {forbidden}"
    logInfo m!"executable audit: {name} clean; axioms {axioms}"

-- In a separate declaration verify the detector's positive control.
run_cmd do
  let witness ← collectAxioms `Fin.instLinearOrderPackage
  unless witness.contains `Classical.choice do
    throwError "expected the bundled Fin ordering to be a positive choice control"

#print axioms Yulang.Goal.Impl.infer
#print axioms Yulang.Goal.main

end Yulang.Goal.ExecutableAuditC711
