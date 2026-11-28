import Yulang.GeneralDeclarativeI65I74FactoredOriginalReadPlan497

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open CommonNominalFullDemand (Head)
open RetainedFull445 (FullProblem)

structure OriginalAvailabilityWire497 where
  index : Nat
  originIndices : Nat × Nat × Nat
  state : WhereAvailability497
  whereDigest : OriginalWhereDigest496
  deriving DecidableEq

structure OriginalCenterConflictWire497 where
  index : Nat
  ordinal : Nat
  clause : Nat
  centerSlot : Nat
  centerOrigin : OpenOriginPoint497
  backed : BackedNonIntHeadReceipt497
  deriving DecidableEq

inductive ExactOriginalWhereWire497 where
  | rawRootCycle
  | availability (wire : OriginalAvailabilityWire497)
  | mismatch (wire : OriginalCenterConflictWire497)
  deriving DecidableEq

def OriginalAvailabilityReceipt497.wire (r : OriginalAvailabilityReceipt497) :
    OriginalAvailabilityWire497 :=
  let c := r.span.origins
  ⟨r.claim.index,(c.lower,c.center,c.upper),r.availability,r.digest⟩

def OriginalCenterConflict497.wire (x : OriginalCenterConflict497) : OriginalCenterConflictWire497 :=
  ⟨x.candidate.index,x.candidate.ordinal,x.candidate.clause,x.center.root.center,x.center.point,x.backed⟩

def checkOriginalAvailabilityRows497 (rows : List (Option OriginalWhereInventoryRow497))
    (r : OriginalAvailabilityWire497) : Bool :=
  match rows[r.index]? with
  | some (some row) => row.availability.any (fun localRead => decide (localRead.wire = r))
  | _ => false

def checkOriginalMismatchRows497 (rows : List (Option OriginalWhereInventoryRow497))
    (r : OriginalCenterConflictWire497) : Bool :=
  match rows[r.index]? with
  | some (some row) => row.mismatch.any (fun localRead => decide (localRead.wire = r))
  | _ => false

def checkExactOriginalWhereWire497 (p : FullProblem) (t : Table) (w : ExactOriginalWhereWire497) : Bool :=
  match inspectFactoredOriginalWhereInventory497 p t,w with
  | .rawRootCycle,.rawRootCycle => true
  | .inventory rows,.availability r => checkOriginalAvailabilityRows497 rows r
  | .inventory rows,.mismatch r => checkOriginalMismatchRows497 rows r
  | _,_ => false

def ExactOriginalWhereWireMeaning497 (p : FullProblem) (t : Table) : ExactOriginalWhereWire497 → Prop
  | .rawRootCycle => RootCycle p.old.state p.old.root
  | .availability wire =>
      ∃ att : Attached p.old.state.core.current.ordinary t,
        ∃ r, OriginalAvailabilityMeaning497 att wire.index r ∧ r.wire = wire
  | .mismatch wire =>
      ¬RootCycle p.old.state p.old.root ∧
      ∃ att : Attached p.old.state.core.current.ordinary t,
        ∃ r, OriginalCenterConflictMeaning497 att wire.index r ∧ r.wire = wire

theorem availability_wire_meaning_is_off_the_actual_raw_root497
    {p : FullProblem} {t : Table} {wire : OriginalAvailabilityWire497}
    (h : ExactOriginalWhereWireMeaning497 p t (.availability wire)) :
    ¬RootCycle p.old.state p.old.root := by
  obtain ⟨_,r,h,_⟩ := h
  rcases r with ⟨span,c,status,dg⟩
  have rel := h.2.2
  cases status <;> exact rel.1.1

theorem availability_rows_check_returns_only_the_exact_read_cell497
    (rows : List (Option OriginalWhereInventoryRow497)) (w : OriginalAvailabilityWire497) :
    checkOriginalAvailabilityRows497 rows w = true ↔
      ∃ row, rows[w.index]? = some (some row) ∧ ∃ r ∈ row.availability, r.wire = w := by
  unfold checkOriginalAvailabilityRows497
  cases found : rows[w.index]? with
  | none => simp
  | some cell =>
    cases cell with
    | none => simp
    | some row => simp [List.any_eq_true]

theorem mismatch_rows_check_returns_only_the_exact_read_cell497
    (rows : List (Option OriginalWhereInventoryRow497)) (w : OriginalCenterConflictWire497) :
    checkOriginalMismatchRows497 rows w = true ↔
      ∃ row, rows[w.index]? = some (some row) ∧ ∃ r ∈ row.mismatch, r.wire = w := by
  unfold checkOriginalMismatchRows497
  cases found : rows[w.index]? with
  | none => simp
  | some cell =>
    cases cell with
    | none => simp
    | some row => simp [List.any_eq_true]

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
