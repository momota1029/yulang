import Yulang.I143StripModels689
import Audit.I143C689UnionGround

namespace Yulang.I143.C689.StripAudit
open Yulang.I143.C687
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (extend)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative raw)

def op := CapturedBoth.declaration 102
def action : Resolved 1 := .request 0 (.lit .unit)
def one : Input 1 := StripModels.strip [op] [] 0 action
def two : Input 1 := StripModels.strip2 [op] [] 0 action

theorem model_sets_same (c : Computation) :
    (raw one).Holds (extend Empty.elim c) ↔ (raw two).Holds (extend Empty.elim c) :=
  StripModels.generated_equiv [op] [] 0 action c

theorem source_sets_same (c : Computation) : Declarative one c ↔ Declarative two c :=
  StripModels.source_equiv [op] [] 0 action c

end Yulang.I143.C689.StripAudit
#print axioms Yulang.I143.C689.StripModels.branch_identical
#print axioms Yulang.I143.C689.StripModels.handler_action_congr
#print axioms Yulang.I143.C689.StripModels.source_equiv
#print axioms Yulang.I143.C689.StripModels.generated_equiv
#print axioms Yulang.I143.C689.StripModels.resumed_residuals
#print axioms Yulang.I143.C689.StripAudit.model_sets_same
