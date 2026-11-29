import Yulang.GeneralDeclarativeI65I74OriginalInventoryReadContext497

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessOrigins350 (Table attach)
open RetainedFull445 (FullProblem)
open CandidateTape485 (visible485 rosterCell485)

structure OriginalWhereReadPlan497 where
  availability : List (RawWhereSpan494 × WhereAvailability497)
  testedCenters : List (OriginalWhereCenter497 × List BackedNonIntHeadReceipt497)

def compileOriginalWhereReadPlan497 (p : FullProblem) (t : Table) : OriginalWhereReadPlan497 :=
  let ctx := originalInventoryReadContext497 p.old.state.core.current.ordinary t
  ⟨(originalWhereSpans497 p.old).filterMap fun a => (probeOriginalSpan497 ctx a).map (a,·),
    (originalWhereCenters497 p).map fun site => (site,ctx.nonInt site.point.field)⟩

def makePlanAvailabilityReceipt497 (p : FullProblem) (i ord : Nat) (d : Declaration)
    (probe : RawWhereSpan494 × WhereAvailability497) : Option OriginalAvailabilityReceipt497 :=
  let (a,status) := probe
  (decodeTailCell497 p (a.names .lower) i ord d).map fun c =>
    ⟨a,c,status,originalWhereDigest496 p a c⟩

def readPlanAvailability497 (plan : OriginalWhereReadPlan497) (p : FullProblem)
    (i ord : Nat) (d : Declaration) : List OriginalAvailabilityReceipt497 :=
  plan.availability.filterMap (makePlanAvailabilityReceipt497 p i ord d)

def readPlanMismatches497 (plan : OriginalWhereReadPlan497) (p : FullProblem)
    (i ord : Nat) (d : Declaration) : List OriginalCenterConflict497 :=
  plan.testedCenters.flatMap fun (site,receipts) =>
    match decodeTailCell497 p site.names i ord d with
    | none => []
    | some c => receipts.map fun evidence => ⟨site,c,evidence⟩

private theorem exact_filterMap_at_members497 {α β : Type} (xs : List α)
    (f g : α → Option β) (agree : ∀ x, x ∈ xs → f x = g x) :
    xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons,List.filterMap_cons,agree x List.mem_cons_self,
      ih (fun y seen => agree y (List.mem_cons_of_mem _ seen))]

theorem read_plan_availability_is_exact497 (p : FullProblem) (t : Table) (i ord : Nat)
    (d : Declaration) (found : rosterCell485 p i = some (ord,d)) :
    readPlanAvailability497 (compileOriginalWhereReadPlan497 p t) p i ord d =
      originalAvailabilityAt497 p t i := by
  simp only [readPlanAvailability497,compileOriginalWhereReadPlan497,List.filterMap_filterMap,
    originalAvailabilityAt497]
  apply exact_filterMap_at_members497
  intro a seen
  have raw := (original_where_span_reader_is_exact497 ..).mp seen
  have orig : decodeOriginalTail497 p (a.names .lower) i =
      decodeTailCell497 p (a.names .lower) i ord d := by
    simp [decodeOriginalTail497,found]
  cases ran : decodeTailCell497 p (a.names .lower) i ord d with
  | none =>
    rw [orig,ran]
    cases probeOriginalSpan497 (originalInventoryReadContext497 p.old.state.core.current.ordinary t) a <;>
      simp [makePlanAvailabilityReceipt497,ran]
  | some c =>
    have actual := (decode_original_tail_exact497 p (a.names .lower) i c).mp (orig.trans ran)
    have check := availability_from_factored_span_probe_is_exact497 (t := t) raw actual.2
    rw [orig,ran]
    change ((probeOriginalSpan497 (originalInventoryReadContext497 p.old.state.core.current.ordinary t) a).map
      (a,·)).bind (makePlanAvailabilityReceipt497 p i ord d) =
        availabilityReceiptFrom497 a c (inspectOriginalTailCell497 p a c t)
    rw [check]
    cases probeOriginalSpan497 (originalInventoryReadContext497 p.old.state.core.current.ordinary t) a <;>
      simp [makePlanAvailabilityReceipt497,ran]

theorem read_plan_mismatches_are_exact497 (p : FullProblem) (t : Table) (i ord : Nat)
    (d : Declaration) (found : rosterCell485 p i = some (ord,d)) :
    readPlanMismatches497 (compileOriginalWhereReadPlan497 p t) p i ord d =
      originalCenterConflictsAt497 p t i := by
  simp only [readPlanMismatches497,compileOriginalWhereReadPlan497,List.flatMap_map,
    context_uses_the_exact_head_receipt_list497,originalCenterConflictsAt497,decodeOriginalTail497,found]
  rfl

def readOriginalWherePlanCell497 (p : FullProblem) (plan : OriginalWhereReadPlan497) (i : Nat) :
    Option OriginalWhereInventoryRow497 :=
  (rosterCell485 p i).map fun (ord,d) =>
    ⟨ord,d,readPlanAvailability497 plan p i ord d,readPlanMismatches497 plan p i ord d⟩

theorem factored_original_roster_cell_is_exact497 (p : FullProblem) (t : Table) (i : Nat) :
    readOriginalWherePlanCell497 p (compileOriginalWhereReadPlan497 p t) i =
      originalWhereInventoryCell497 p t i := by
  cases read : rosterCell485 p i with
  | none => simp [readOriginalWherePlanCell497,originalWhereInventoryCell497,read]
  | some cell =>
    rcases cell with ⟨ord,d⟩
    simp [readOriginalWherePlanCell497,originalWhereInventoryCell497,read,
      read_plan_availability_is_exact497 p t i ord d read,
      read_plan_mismatches_are_exact497 p t i ord d read]

/-- Build one source/visibility plan after the original gates. A new
signature does not imply a new trust or selection rule. -/
def inspectFactoredOriginalWhereInventory497 (p : FullProblem) (t : Table) :
    OriginalWhereInventory497 :=
  let s := p.old.state.core.current.ordinary
  if checkRawDemandCycle496 s p.old.root.demand then .rawRootCycle
  else if (attach s t).isSome then
    let plan := compileOriginalWhereReadPlan497 p t
    .inventory ((List.range (visible485 p).length).map (readOriginalWherePlanCell497 p plan))
  else .malformedPhysicalTable

theorem factored_original_where_inventory_is_exact_for_every_packet497 (p : FullProblem) (t : Table) :
    inspectFactoredOriginalWhereInventory497 p t = inspectOriginalWhereInventory497 p t := by
  simp only [inspectFactoredOriginalWhereInventory497,inspectOriginalWhereInventory497]
  split
  · rfl
  · split
    · simp [originalWhereInventoryRows497,factored_original_roster_cell_is_exact497]
    · rfl

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
