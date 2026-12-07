import Yulang.I143AxisFamily680

namespace Yulang.I143.C680.FrozenWorklistAudit
open Yulang.I142.C677 (Input raw)
open Yulang.I141.C675 (eraseZeroUniversals flatProblem solveClause)
open CommonEffectPackedClauses (pack typeAtoms)
open CommonEffectClauseNormalisation (normalise)
open Core.PresenceGeneration (TyTerm)

def source (result : TyTerm Empty) : Input 1 :=
  AxisFamily.input 31 (AnnotatedFamily.ar .bottom .top) result [71]

/-- This diagnostic records the unchanged frozen path. It uses the
uncompacted clause at each layer, not a substituted representative. -/
def layers (result : TyTerm Empty) :=
  (normalise (CommonEffectPreparedGeneration.prepare (eraseZeroUniversals (raw (source result))))).map
    (List.map fun c =>
      let atoms := pack c
      let values := typeAtoms atoms
      let split := CommonPresenceConstraintGraph.splitAtoms values
      let graph := CommonPresenceConstraintGraph.compile values
      let work := CommonBoundRefWorklist.originalEdges split.pool graph.edges
      let initial := CommonBoundRefWorklist.rigid split.pool work
      [c.locals,atoms.length,(CommonRowHeadSolver.solve (flatProblem atoms)).length,
       (CommonBoundRefWorklist.run split.pool work).length,
       (CommonEffectPackedClauses.solve atoms).length,(solveClause c).length,
       initial.length,(initial.filter fun e => (CommonBoundRefWorklist.inspect split.pool e).isEmpty).length])

-- Local slots, atoms, flat row solutions, final worklist states,
-- mixed solutions, top-level alternatives, initial rigid edges,
-- initial rigid edges with no inspection branch.
#guard layers .bottom == some [[12,17,1,0,0,0,2,0]]
#guard layers (.base .bool) == some [[12,17,1,0,0,0,2,0]]
end Yulang.I143.C680.FrozenWorklistAudit
