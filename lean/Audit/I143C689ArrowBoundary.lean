import Yulang.I143ArrowUnionBoundary689
import Audit.I143C689GuardedUnionBridge

namespace Yulang.I143.C689.ArrowBoundaryAudit
open Yulang.I143.C687
open Yulang.I142.C677 (Input)

def has_nested_union (i : Input s) : Bool :=
  ((UnsupportedGrammar.selected i).getD []).any fun c =>
    (CommonEffectPackedClauses.typeAtoms (CommonEffectPackedClauses.pack c)).any fun a =>
      match a with
      | .tyLe (.arrow (.union (.base .bool) (.base .int)) _ (.var _) _) (.arrow (.var _) _ (.var _) _) =>
        !UnsupportedGrammar.childrenSupported a
      | _ => false

#guard has_nested_union MinimalUnionCounterexample.input
#guard !(has_nested_union MinimalUnionCounterexample.control)

end Yulang.I143.C689.ArrowBoundaryAudit
#print axioms Yulang.I143.C689.ArrowUnionBoundary.contravariant_union
#print axioms Yulang.I143.C689.ArrowUnionBoundary.impossible_disjunctive_rewrite
