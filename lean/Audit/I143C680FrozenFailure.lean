import Yulang.I143AxisFamily680

/-! Inspect the actual frozen query order. The small trace limit is only
for this diagnostic; it is not a fuel argument to inference. -/
namespace Yulang.I143.C680.FrozenFailure
open PresenceOpenTailGenerationLowering (Pool)
open CommonSymbolicBoundInspection (BoundRef)
open CommonBoundRefWorklist (inventory rigid inspect State originalEdges)
open CommonGeneratedBoundInspection (PoolSource)
open CommonBoundRefInspection (dispatchOriginal)
open CommonEffectPackedClauses (pack typeAtoms)
open CommonEffectClauseNormalisation (normalise)
open Yulang.I141.C675 (eraseZeroUniversals)
open Yulang.I142.C677 (Input raw)
open Core.PresenceGeneration (TyTerm)

theorem original_top_not_dispatched (pool : Pool n) (sourceRef targetRef : BoundRef (Fin pool.size))
    (source : PoolSource pool) (member : (.top : TyTerm (Fin n)) ∈ pool.terms) :
    dispatchOriginal pool sourceRef source .top member targetRef = [] := rfl

theorem top_is_reflexive : Common.Subtype .top .top := Common.subtype_refl _

def showRef (pool : Pool n) : BoundRef (Fin pool.size) → String
  | .top => "specialTop"
  | .original i =>
    match pool.termAt i with
    | .top => "literalTop"
    | .bottom => "literalBottom"
    | .base .bool => "literalBool"
    | _ => "other"
  | _ => "other"

def failures (pool : Pool n) : Nat → State pool → List (String × String)
  | 0,_ => [("limit","limit")]
  | fuel+1,st =>
    match FiniteBranchingWorklist.pending (inventory pool) (rigid pool) st with
    | none => [("finished","finished")]
    | some e =>
      let bs := inspect pool e
      if bs.isEmpty then [(showRef pool e.1.val,showRef pool e.2.val)]
      else bs.flatMap (fun b => failures pool fuel (FiniteBranchingWorklist.advance st e b))

def actualFailures (result : TyTerm Empty) :=
  let source : Input 1 := AxisFamily.input 31 (AnnotatedFamily.ar .bottom .top) result [71]
  (normalise (CommonEffectPreparedGeneration.prepare (eraseZeroUniversals (raw source)))).map
    (List.map fun c =>
      let vals := typeAtoms (pack c)
      let split := CommonPresenceConstraintGraph.splitAtoms vals
      let graph := CommonPresenceConstraintGraph.compile vals
      failures split.pool 30
        (FiniteBranchingWorklist.initial (originalEdges split.pool graph.edges) []))

#guard actualFailures .bottom == some [[("literalTop","literalTop")]]
#guard actualFailures (.base .bool) == some [[("literalBool","literalBottom")]]

end Yulang.I143.C680.FrozenFailure

#print axioms Yulang.I143.C680.FrozenFailure.original_top_not_dispatched
#print axioms Yulang.I143.C680.FrozenFailure.top_is_reflexive
