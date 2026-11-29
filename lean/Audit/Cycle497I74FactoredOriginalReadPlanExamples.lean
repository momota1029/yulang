import Yulang.GeneralDeclarativeI65I74FactoredOriginalReadPlan497
import Yulang.GeneralDeclarativeI65I74OriginalWhereFixture497

set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
open Fixture497
open GeneralDeclarativeI65 (Origin)
open GeneralDeclarativeWitnessOrigins350 (Table)
open RetainedFull445 (liftProblem FullProblem)

def doubleCenter497 : List Origin := spanOrigins ++ [⟨3,[71,7],openTerm 20 4 5⟩]
def plannedDuplicateSpan497 : FullProblem :=
  liftProblem ((buildSpan tripletRows doubleCenter497 [offRole,original,decoy,sibling]).get rfl)

structure FactoredProbeRow497 where
  authoredOrdinal : Nat
  availability : List (Nat × Nat)
  mismatch : List (Nat × Nat)
  deriving DecidableEq

def factoredInventoryProbe497 (p : FullProblem) (t : Table) : Option (List (Option FactoredProbeRow497)) :=
  match inspectFactoredOriginalWhereInventory497 p t with
  | .inventory rows => some (rows.map (Option.map fun row =>
      ⟨row.ordinal,row.availability.map (fun r => (r.span.origins.center,r.claim.clause)),
       row.mismatch.map (fun r => (r.center.point.index,r.candidate.clause))⟩))
  | _ => none

theorem factored_entry_keeps_both_origin_receipts_in_each_written_candidate497 :
    factoredInventoryProbe497 plannedDuplicateSpan497 (tripletTable [77]) =
      some [some ⟨1,[(1,66),(3,66)],[]⟩,some ⟨2,[],[]⟩,some ⟨3,[(1,71),(3,71)],[]⟩] ∧
    factoredInventoryProbe497 pairProblem (pointTable pairPayload [77]) = some [some ⟨0,[],[(0,66)]⟩] ∧
    factoredInventoryProbe497 rawCycleProblem ⟨[intRow 117],[],[]⟩ = none := by
  decide +kernel

#print axioms factored_entry_keeps_both_origin_receipts_in_each_written_candidate497
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
