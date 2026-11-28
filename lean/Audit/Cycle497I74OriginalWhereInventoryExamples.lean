import Yulang.GeneralDeclarativeI65I74OriginalInventoryConsistency497
import Yulang.GeneralDeclarativeI65I74OriginalWhereFixture497

set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 512
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
open Fixture497
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessOrigins350 (Table)
open CommonNominalFullDemand (Head)
open RetainedFull445 (liftProblem FullProblem)

def inventoryFixture497 : FullProblem :=
  liftProblem ((buildSpan tripletRows spanOrigins [offRole,original,decoy,sibling]).get rfl)

structure InventoryTestRow497 where
  ordinal : Nat
  declID : Nat
  availability : List (WhereAvailability497 × OriginalWhereDigest496)
  mismatch : List (Nat × Nat × CommonNominalFullDemand.Head)
  deriving DecidableEq

def inventoryView497 (p : FullProblem) (t : Table) : Option (List (Option InventoryTestRow497)) :=
  match inspectOriginalWhereInventory497 p t with
  | .inventory rows => some (rows.map (Option.map fun r =>
      ⟨r.ordinal,r.declaration.id,r.availability.map (fun x => (x.availability,x.digest)),
        r.mismatch.map (fun x => (x.candidate.clause,x.center.point.index,x.backed.tag))⟩))
  | _ => none

def otherDigest497 : OriginalWhereDigest496 := {literalDigest with ordinal := 3, clause := 71}

theorem inventory_discovers_two_literal_children_without_input_receipts497 :
    inventoryView497 inventoryFixture497 (tripletTable []) =
      some [some ⟨1,57,[(.delayed,literalDigest)],[]⟩,
        some ⟨2,58,[],[]⟩,some ⟨3,202,[(.delayed,otherDigest497)],[]⟩] ∧
    inventoryView497 inventoryFixture497 (tripletTable [77]) =
      some [some ⟨1,57,[(.ready,literalDigest)],[]⟩,
        some ⟨2,58,[],[]⟩,some ⟨3,202,[(.ready,otherDigest497)],[]⟩] := by
  decide +kernel

theorem inventory_does_not_confuse_unreported_or_unreleased_with_ready497 :
    inventoryView497 inventoryFixture497 (tripletTable [] false) =
      some [some ⟨1,57,[],[]⟩,some ⟨2,58,[],[]⟩,some ⟨3,202,[],[]⟩] ∧
    inventoryView497 pairProblem (pointTable pairPayload []) = some [some ⟨0,57,[],[]⟩] := by
  decide +kernel

theorem unified_inventory_distinguishes_typed_center_mismatch_from_outside_scope497 :
    inventoryView497 pairProblem (pointTable pairPayload [77]) =
      some [some ⟨0,57,[],[(66,0,.pair)]⟩] ∧
    inventoryView497 strProblem (pointTable (.primitive (.scalar .str) []) [77]) =
      some [some ⟨0,57,[],[(66,0,.base .str)]⟩] ∧
    inventoryView497 wrongArityProblem (pointTable wrongArityPayload [77]) =
      some [some ⟨0,57,[],[]⟩] := by
  decide +kernel

def invalidInventoryTable497 : Table := ⟨[intRow 1001],[],[]⟩

def inventoryGateCode497 (p : FullProblem) (t : Table) : Nat :=
  match inspectOriginalWhereInventory497 p t with
  | .rawRootCycle => 1
  | .malformedPhysicalTable => 2
  | .inventory _ => 3

theorem actual_root_cycle_is_a_gate_even_if_the_visibility_packet_is_physically_bad497 :
    inventoryGateCode497 rawCycleProblem invalidInventoryTable497 = 1 ∧
    inventoryGateCode497 inventoryFixture497 invalidInventoryTable497 = 2 ∧
    inventoryGateCode497 inventoryFixture497 (tripletTable []) = 3 := by
  decide +kernel

#print axioms inventory_discovers_two_literal_children_without_input_receipts497
#print axioms inventory_does_not_confuse_unreported_or_unreleased_with_ready497
#print axioms unified_inventory_distinguishes_typed_center_mismatch_from_outside_scope497
#print axioms actual_root_cycle_is_a_gate_even_if_the_visibility_packet_is_physically_bad497
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.Test497
