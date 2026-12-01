import Yulang.GeneralDeclarativeI65I74G17Wire531
import Yulang.GeneralDeclarativeI65I74StructuralWhereAssociatedEntry432

namespace Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
open ExactUnfinished531 (PhysicalSite531)
open WhereAssociated432 (compareWrites432 compare_writes_exact432)

structure PortAddress532 where
  receiver : PhysicalSite531
  receiverUpper : Nat
  rootOccurrence : List Nat
  rootRole : Nat
  originalWhereOrdinals : List Nat
  physicalRow : Nat
  deriving DecidableEq, Repr

structure PortWire532 where
  address : PortAddress532
  output : Check408.Write

def comparePort532 (actual offered : PortWire532) : Bool :=
  decide (offered.address = actual.address) && compareWrites432 [offered.output] [actual.output]

theorem compare_completed_port_exact532 (actual offered : PortWire532) :
    comparePort532 actual offered = true ↔ offered = actual := by
  unfold comparePort532
  rw [Bool.and_eq_true,decide_eq_true_eq,compare_writes_exact432]
  cases actual
  cases offered
  simp

/-- An epoch supplied by the caller with its exact ordered retained
writes. Revision is an opaque identity of the caller's snapshot;
no claim that ledger cardinality, semantic equality, or a solver
counter is an epoch identity. A receipt cannot advance this epoch. -/
structure ReleaseEpoch532 where
  revision : Nat
  retained : List Check408.Write

def sameEpoch532 (current offered : ReleaseEpoch532) : Bool :=
  (current.revision == offered.revision) && compareWrites432 offered.retained current.retained

theorem compare_release_epoch_exact532 (current offered : ReleaseEpoch532) :
    sameEpoch532 current offered = true ↔ offered = current := by
  unfold sameEpoch532
  rw [Bool.and_eq_true,beq_iff_eq,compare_writes_exact432]
  cases current
  cases offered
  simp [eq_comm]

structure ReleaseRecord532 where
  epoch : ReleaseEpoch532
  port : PortWire532

def compareRelease532 (current offered : ReleaseRecord532) : Bool :=
  sameEpoch532 current.epoch offered.epoch && comparePort532 current.port offered.port

theorem compare_release_record_exact532 (current offered : ReleaseRecord532) :
    compareRelease532 current offered = true ↔ offered = current := by
  unfold compareRelease532
  rw [Bool.and_eq_true,compare_release_epoch_exact532,compare_completed_port_exact532]
  cases current
  cases offered
  simp

inductive ReleaseResult532 where
  | rawRootK2
  | noCurrentRelease
  | reopened
  deriving DecidableEq, Repr

/-- The original typed read and the independent release list are inputs
to the scoped adapter, not fields chosen by the submitted witness. No
writes or permission are created by an accepted release. -/
def readReleased532 (raw : Bool) (original : Option ReleaseRecord532)
    (allowed : List ReleaseRecord532) (offered : ReleaseRecord532) : ReleaseResult532 :=
  if raw then .rawRootK2 else
    match original with
    | some actual =>
      if compareRelease532 actual offered && allowed.any (compareRelease532 actual)
        then .reopened else .noCurrentRelease
    | none => .noCurrentRelease

theorem read_released_exactly_with_original_receipt_and_current_grant532
    (raw : Bool) (source : Option ReleaseRecord532)
    (allowed : List ReleaseRecord532) (offered : ReleaseRecord532) :
    readReleased532 raw source allowed offered = .reopened ↔
      raw = false ∧ source = some offered ∧ offered ∈ allowed := by
  cases raw
  · cases source with
    | none => simp [readReleased532]
    | some actual =>
      have has : allowed.any (compareRelease532 actual) = true ↔ actual ∈ allowed := by
        rw [List.any_eq_true]
        constructor
        · rintro ⟨x, mem, eq⟩
          simpa only [(compare_release_record_exact532 ..).mp eq] using mem
        · intro mem
          exact ⟨actual,mem,(compare_release_record_exact532 ..).mpr rfl⟩
      unfold readReleased532
      simp only [Bool.false_eq_true,ite_false,Option.some.injEq,true_and]
      split
      · rename_i good
        have checks : compareRelease532 actual offered = true ∧
            allowed.any (compareRelease532 actual) = true := by
          simpa only [Bool.and_eq_true] using good
        have eq := (compare_release_record_exact532 ..).mp checks.1
        subst offered
        exact ⟨fun _ => ⟨rfl,has.mp checks.2⟩,fun _ => rfl⟩
      · rename_i bad
        constructor
        · intro h; cases h
        · rintro ⟨eq,hit⟩
          subst offered
          have yes : (compareRelease532 actual actual && allowed.any (compareRelease532 actual)) = true := by
            simp only [Bool.and_eq_true]
            exact ⟨(compare_release_record_exact532 ..).mpr rfl,has.mpr hit⟩
          exact (bad yes).elim
  · simp [readReleased532]

theorem raw_root_K2_is_neither_missing_grant_nor_reopened532
    (raw : Bool) (source : Option ReleaseRecord532)
    (allowed : List ReleaseRecord532) (offered : ReleaseRecord532) :
    readReleased532 raw source allowed offered = .rawRootK2 ↔ raw = true := by
  cases raw with
  | false =>
    cases source with
    | none => simp [readReleased532]
    | some actual =>
      simp only [readReleased532,Bool.false_eq_true,ite_false,iff_false]
      split <;> decide
  | true => simp [readReleased532]

end Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
