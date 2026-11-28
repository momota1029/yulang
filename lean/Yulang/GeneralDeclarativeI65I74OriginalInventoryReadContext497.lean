import Yulang.GeneralDeclarativeI65I74OriginalWhereInventory497

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessOrigins350 (Table)
open GeneralDeclarativeLowerKnown321 (constructorTag)
open RetainedFull445 (FullProblem)

structure OriginalInventoryReadContext497 where
  rows : List Equation
  aliases : Nat → Nat → Bool

def originalInventoryReadContext497 (s : GeneralDeclarativeHead320.State) (t : Table) :
    OriginalInventoryReadContext497 :=
  ⟨GeneralDeclarativeWitnessOrigins350.visible t,projectedAliasGraph496 s t⟩

def OriginalInventoryReadContext497.scalar (ctx : OriginalInventoryReadContext497) (site : Nat)
    (criterion : Inference.Base → Bool) : Bool :=
  ctx.rows.any fun row => ctx.aliases site row.left && (zeroScalar496 row).elim false criterion

def OriginalInventoryReadContext497.constructorAt (ctx : OriginalInventoryReadContext497) (site : Nat) : Bool :=
  ctx.rows.any fun row => ctx.aliases site row.left && (constructorTag row.right).isSome

def OriginalInventoryReadContext497.nonInt (ctx : OriginalInventoryReadContext497) (site : Nat) :
    List BackedNonIntHeadReceipt497 :=
  ctx.rows.filterMap (backedNonIntReceiptFrom497 ctx.aliases site)

theorem context_uses_the_exact_projected_scalar497 (s : GeneralDeclarativeHead320.State)
    (t : Table) (site : Nat) (criterion : Inference.Base → Bool) :
    (originalInventoryReadContext497 s t).scalar site criterion = checkProjectedScalar496 s t site criterion := rfl

theorem context_uses_the_exact_projected_constructor497 (s : GeneralDeclarativeHead320.State)
    (t : Table) (site : Nat) :
    (originalInventoryReadContext497 s t).constructorAt site = checkProjectedConstructor496 s t site := rfl

theorem context_uses_the_exact_head_receipt_list497 (s : GeneralDeclarativeHead320.State)
    (t : Table) (site : Nat) :
    (originalInventoryReadContext497 s t).nonInt site = backedNonIntHeadReceipts497 s t site := rfl

def probeOriginalSpan497 (ctx : OriginalInventoryReadContext497) (a : RawWhereSpan494) :
    Option WhereAvailability497 :=
  if ctx.scalar a.field.center (fun b => decide (b ≠ .int)) then none
  else if ctx.scalar a.field.center (fun b => decide (b = .int)) then
    if ctx.constructorAt a.tail.lower then some .ready else some .delayed
  else none

private theorem finite_availability_plan_identity497 (bad good tail : Bool)
    (a : RawWhereSpan494) (c : RawTailCandidateClaim493) (site : OriginalWhereDigest496) :
    availabilityReceiptFrom497 a c
      (if bad then some (.fieldMismatch c.ordinal)
       else if good then if tail then some (.lowerReady site) else some (.lowerDelayed site)
       else none) =
    (if bad then none else if good then
        if tail then some WhereAvailability497.ready else some .delayed else none).map
      (fun status => ⟨a,c,status,site⟩) := by
  cases bad <;> cases good <;> cases tail <;> rfl

theorem availability_from_factored_span_probe_is_exact497
    {p : FullProblem} {t : Table} {a : RawWhereSpan494} {c : RawTailCandidateClaim493}
    (raw : OriginalWhereSpan496 p.old a) (claim : OriginalRosterTailCandidate493 p (a.names .lower) c) :
    availabilityReceiptFrom497 a c (inspectOriginalTailCell497 p a c t) =
      (probeOriginalSpan497 (originalInventoryReadContext497 p.old.state.core.current.ordinary t) a).map
        (fun status => ⟨a,c,status,originalWhereDigest496 p a c⟩) := by
  have loc := (check_original_field_locator_exact496 ..).mpr
    (original_correlated_shape_gives_its_field_locator496 raw claim)
  have checked := (check_original_where_span_exact496 ..).mpr raw
  let s := p.old.state.core.current.ordinary
  have bad : (originalInventoryReadContext497 s t).scalar a.field.center (fun b => decide (b ≠ .int)) =
      checkBackedScalarConflict496 s t a.field.center := rfl
  have good : (originalInventoryReadContext497 s t).scalar a.field.center (fun b => decide (b = .int)) =
      checkBackedScalarInt496 s t a.field.center := rfl
  change availabilityReceiptFrom497 a c (inspectOriginalTailCell497 p a c t) =
    (probeOriginalSpan497 (originalInventoryReadContext497 s t) a).map
      (fun status => ⟨a,c,status,originalWhereDigest496 p a c⟩)
  simp only [inspectOriginalTailCell497,probeOriginalSpan497,bad,good,
    context_uses_the_exact_projected_constructor497,loc,checked,decideOriginalWhereReport496,
    Bool.false_eq_true,↓reduceIte,Bool.true_and]
  exact finite_availability_plan_identity497 _ _ _ _ _ _

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
