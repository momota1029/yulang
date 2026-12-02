import Yulang.GeneralDeclarativeI65I74SurfaceSolvedWhereFrame583
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedWhereRivals583
import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveInference583

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
open SolvedWhere583 S3.NominalWhere579

#print axioms a_solved_probe_retains_the_exact_original_pending_parent
#print axioms both_real_where_parents_share_one_written_recursive_operand
#print axioms real_recursive_rivals_apply_the_entire_fixed_goal

/- Runtime regression only: the reported tuple is not used as a proof
of a source judgment or as evidence for a role selection. -/
#eval (read (Emit574.emittedTape recursiveRivalFile 11)).map (List.map fun r =>
  (r.parent.registryOrdinal,r.parent.clauseSpan.startByte,r.pointSlot,r.childPath))
#eval (inferWrittenRecursiveScheme (Emit574.emittedTape recursiveRivalFile 11)).map (fun (a,_) => a)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
