import Lean
import Goal.GraphCompositionC712
import Goal.GraphArrowDomain
import Goal.Main

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ExecutableAuditC712

open Lean

run_cmd do
  let chosen := [
    `Yulang.Goal.Impl.infer,
    `Yulang.Goal.LexicalWitness.hasWitness,
    `Yulang.Goal.FiniteLowerGraph.sparseClose,
    `Yulang.Goal.FiniteLowerGraph.finish,
    `Yulang.Goal.MixedMono.plainCheck,
    `Yulang.Goal.MixedMono.inspectLexical,
    `Yulang.Goal.AliasRoutes.certifiedLexical,
    `Yulang.Goal.DefaultCase.runTree,
    `Yulang.Goal.GraphNormalize.decision,
    `Yulang.Goal.GraphFreeDemand.shrink,
    `Yulang.Goal.GraphFreeDemand.bridge,
    `Yulang.Goal.GraphDomainClosure.prepare,
    `Yulang.Goal.GraphClosedCall.prepare,
    `Yulang.Goal.GraphStructural.expand,
    `Yulang.Goal.GraphArrowDomain.requirements,
    `Yulang.Goal.JoinCallableProposal.proposeCommon,
    `Yulang.Goal.JoinCallableProposal.proposeRecord]
  for name in chosen do
    unless !(Lean.isNoncomputable (← getEnv) name) do
      throwError "C712 executable marked noncomputable: {name}"
    let axioms ← collectAxioms name
    let forbidden := axioms.filter (fun item => item != `propext && item != `Quot.sound)
    unless forbidden.isEmpty do
      throwError "C712 executable depends on forbidden axiom(s): {name}: {forbidden}"
    logInfo m!"C712 executable gate PASS: {name} {axioms}"

run_cmd do
  let names := [
    `Yulang.Goal.GraphNormalize.working_exact,
    `Yulang.Goal.GraphFreeDemand.shrink_equisatisfiable,
    `Yulang.Goal.GraphFreeDemand.shrink_fixed,
    `Yulang.Goal.GraphFreeDemand.bridge_equisatisfiable,
    `Yulang.Goal.FiniteLowerGraph.sparseReached_eq,
    `Yulang.Goal.FiniteLowerGraph.finish_eq,
    `Yulang.Goal.GraphDomainClosure.prepare_bound_count,
    `Yulang.Goal.GraphRuntimeC712.public_rejects_if_exact_negative,
    `Yulang.Goal.AliasRoutes.certifiedLexical_eq,
    `Yulang.Goal.ApplyPrincipal.complete_wildcard_case,
    `Yulang.Goal.DefaultCase.runTree_case_complete,
    `Yulang.Goal.GraphNormalize.positive_complete,
    `Yulang.Goal.GraphNormalize.no_has_no_model,
    `Yulang.Goal.GraphDomainClosure.prepare_equisatisfiable,
    `Yulang.Goal.GraphPlannedRuntimeC712.complete_planned_lambda,
    `Yulang.Goal.GraphPlannedRuntimeC712.complete_planned_defaults,
    `Yulang.Goal.GraphSharedRuntimeC712.complete_computed_let,
    `Yulang.Goal.GraphSharedRuntimeC712.complete_bound_case,
    `Yulang.Goal.GraphValueRuntimeC712.complete_bounded_value,
    `Yulang.Goal.GraphCompositionC712.complete_compositions,
    `Yulang.Goal.GraphCompositionC712.principal_compositions]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter
      (fun x => x != `propext && x != `Classical.choice && x != `Quot.sound)
    unless forbidden.isEmpty do
      throwError "C712 proof depends on forbidden axiom(s): {name}: {forbidden}"
    logInfo m!"C712 proof gate PASS: {name} {axioms}"

#print axioms Yulang.Goal.Impl.infer
#print axioms Yulang.Goal.main

end Yulang.Goal.ExecutableAuditC712
