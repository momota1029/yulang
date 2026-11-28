import Yulang.GeneralDeclarativeI65I74OriginalScalarInspection496
import Yulang.GeneralDeclarativeI65I74RawStructuralCycle496

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeLowerKnown321 (Knows Delayed Ready)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support)
open RetainedFull445 (FullProblem)

structure OriginalWhereDigest496 where
  ordinal : Nat
  clause : Nat
  occurrence : List Nat
  lower : Nat
  center : Nat
  upper : Nat
  deriving DecidableEq

inductive OriginalWhereReport496 where
  | rawRootCycle
  | fieldMismatch (ordinal : Nat)
  | lowerDelayed (whereSite : OriginalWhereDigest496)
  | lowerReady (whereSite : OriginalWhereDigest496)
  deriving DecidableEq

def originalWhereDigest496 (p : FullProblem) (a : RawWhereSpan494)
    (c : RawTailCandidateClaim493) : OriginalWhereDigest496 :=
  ⟨c.ordinal,c.clause,(spanWhereQuery494 p a).occurrence,a.tail.lower,a.tail.center,a.tail.upper⟩

def decideOriginalWhereReport496 (root locator conflict fullSpan centerInt lowerKnown : Bool)
    (site : OriginalWhereDigest496) : Option OriginalWhereReport496 :=
  if root then some .rawRootCycle
  else if locator then
    if conflict then some (.fieldMismatch site.ordinal)
    else if fullSpan && centerInt then
      if lowerKnown then some (.lowerReady site) else some (.lowerDelayed site)
    else none
  else none

/-- Only a local report at a checked original roster position. The raw
root priority is computed on the entire unfiltered ordinary state. -/
def originalWhereReport496 (p : FullProblem) (a : RawWhereSpan494)
    (c : RawTailCandidateClaim493) (t : Table) : Option OriginalWhereReport496 :=
  let s := p.old.state.core.current.ordinary
  if checkRawDemandCycle496 s p.old.root.demand then some .rawRootCycle
  else if checkOriginalFieldLocator496 p a c then
    if checkBackedScalarConflict496 s t a.field.center then some (.fieldMismatch c.ordinal)
    else if checkOriginalWhereSpan496 p.old a && checkBackedScalarInt496 s t a.field.center then
      if checkProjectedConstructor496 s t a.tail.lower then
        some (.lowerReady (originalWhereDigest496 p a c))
      else some (.lowerDelayed (originalWhereDigest496 p a c))
    else none
  else none

theorem original_where_early_gate_matches_decision496 (p : FullProblem) (a : RawWhereSpan494)
    (c : RawTailCandidateClaim493) (t : Table) :
    originalWhereReport496 p a c t =
      let s := p.old.state.core.current.ordinary
      decideOriginalWhereReport496
        (checkRawDemandCycle496 s p.old.root.demand)
        (checkOriginalFieldLocator496 p a c)
        (checkBackedScalarConflict496 s t a.field.center)
        (checkOriginalWhereSpan496 p.old a)
        (checkBackedScalarInt496 s t a.field.center)
        (checkProjectedConstructor496 s t a.tail.lower)
        (originalWhereDigest496 p a c)
  := rfl

def checkOriginalWhereReport496 (p : FullProblem) (a : RawWhereSpan494)
    (c : RawTailCandidateClaim493) (t : Table) (r : OriginalWhereReport496) : Bool :=
  decide (originalWhereReport496 p a c t = some r)

def originalWhereHasFieldConflict496 {p : FullProblem} {t : Table}
    (attached : Attached p.old.state.core.current.ordinary t) (a : RawWhereSpan494) : Prop :=
  ∃ base, base ≠ .int ∧
    Knows (restriction (support attached)) a.field.center (.primitive (.scalar base) 0)

def originalPreparedWhere496 {p : FullProblem} {t : Table}
    (attached : Attached p.old.state.core.current.ordinary t) (a : RawWhereSpan494)
    (c : RawTailCandidateClaim493) : Prop :=
  ¬ RootCycle p.old.state p.old.root ∧ OriginalFieldLocator496 p a c ∧
    ¬originalWhereHasFieldConflict496 attached a ∧ OriginalWhereSpan496 p.old a ∧
    Knows (restriction (support attached)) a.field.center (.primitive (.scalar .int) 0)

def OriginalWhereReportMeaning496 {p : FullProblem} {t : Table}
    (attached : Attached p.old.state.core.current.ordinary t)
    (a : RawWhereSpan494) (c : RawTailCandidateClaim493) : OriginalWhereReport496 → Prop
  | .rawRootCycle => RootCycle p.old.state p.old.root
  | .fieldMismatch ordinal => ¬ RootCycle p.old.state p.old.root ∧
      OriginalFieldLocator496 p a c ∧ originalWhereHasFieldConflict496 attached a ∧
      ordinal = c.ordinal
  | .lowerDelayed site => originalPreparedWhere496 attached a c ∧
      Delayed (support attached) (spanWhereQuery494 p a).demand ∧ site = originalWhereDigest496 p a c
  | .lowerReady site => originalPreparedWhere496 attached a c ∧
      Ready (support attached) (spanWhereQuery494 p a).demand ∧ site = originalWhereDigest496 p a c

theorem check_raw_K2_is_original_RootCycle496 (p : FullProblem) :
    checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand = true ↔
      RootCycle p.old.state p.old.root :=
  check_raw_demand_cycle_exact496 _ _

theorem checked_projected_lower_matches_where_readiness496 {p : FullProblem} {t : Table}
    (attached : Attached p.old.state.core.current.ordinary t) (a : RawWhereSpan494) :
    checkProjectedConstructor496 p.old.state.core.current.ordinary t a.tail.lower = true ↔
      Ready (support attached) (spanWhereQuery494 p a).demand := by
  rw [check_projected_constructor_exact496 attached]
  simp [Ready,spanWhereQuery494]

theorem checked_projected_lower_matches_where_delay496 {p : FullProblem} {t : Table}
    (attached : Attached p.old.state.core.current.ordinary t) (a : RawWhereSpan494) :
    checkProjectedConstructor496 p.old.state.core.current.ordinary t a.tail.lower = false ↔
      Delayed (support attached) (spanWhereQuery494 p a).demand := by
  rw [original_span_where_delayed_iff_lower_unknown494 p a]
  constructor
  · intro no tag known
    have yes := (check_projected_constructor_exact496 attached _).mpr ⟨tag,known⟩
    rw [no] at yes
    cases yes
  · intro none
    cases b : checkProjectedConstructor496 p.old.state.core.current.ordinary t a.tail.lower
    · rfl
    · obtain ⟨tag,known⟩ := (check_projected_constructor_exact496 attached _).mp b
      exact False.elim (none tag known)

private theorem original_report_bool_exact496 (root locator conflict fullSpan centerInt lowerKnown : Bool)
    (site : OriginalWhereDigest496) (r : OriginalWhereReport496) :
    decideOriginalWhereReport496 root locator conflict fullSpan centerInt lowerKnown site = some r ↔
      match r with
      | .rawRootCycle => root = true
      | .fieldMismatch ord => root = false ∧ locator = true ∧ conflict = true ∧ ord = site.ordinal
      | .lowerDelayed actual => root = false ∧ locator = true ∧ conflict = false ∧
          fullSpan = true ∧ centerInt = true ∧ lowerKnown = false ∧ actual = site
      | .lowerReady actual => root = false ∧ locator = true ∧ conflict = false ∧
          fullSpan = true ∧ centerInt = true ∧ lowerKnown = true ∧ actual = site := by
  cases r <;> cases root <;> cases locator <;> cases conflict <;> cases fullSpan <;>
    cases centerInt <;> cases lowerKnown <;> simp [decideOriginalWhereReport496,eq_comm]

theorem check_original_where_report_exact496 {p : FullProblem} {t : Table}
    (attached : Attached p.old.state.core.current.ordinary t) (a : RawWhereSpan494)
    (c : RawTailCandidateClaim493) (r : OriginalWhereReport496) :
    checkOriginalWhereReport496 p a c t r = true ↔ OriginalWhereReportMeaning496 attached a c r := by
  simp only [checkOriginalWhereReport496,decide_eq_true_eq,original_where_early_gate_matches_decision496,original_report_bool_exact496]
  have rootFalse :
      checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand = false ↔
        ¬ RootCycle p.old.state p.old.root := by
    rw [← check_raw_K2_is_original_RootCycle496 p]
    simp
  have conflictFalse :
      checkBackedScalarConflict496 p.old.state.core.current.ordinary t a.field.center = false ↔
        ¬ originalWhereHasFieldConflict496 attached a := by
    unfold originalWhereHasFieldConflict496
    rw [←check_backed_nonint_exact496 attached a.field.center]
    simp
  cases r <;> simp only [OriginalWhereReportMeaning496,originalPreparedWhere496,
    originalWhereHasFieldConflict496,rootFalse,conflictFalse,check_raw_K2_is_original_RootCycle496,
    check_original_field_locator_exact496,check_backed_nonint_exact496 attached,
    check_original_where_span_exact496,check_backed_int_exact496 attached,
    checked_projected_lower_matches_where_delay496 attached,
    checked_projected_lower_matches_where_readiness496 attached]
  · rfl
  · simp [and_assoc]
  · simp [and_assoc]

theorem a_checked_root_cycle_precludes_either_where_availability_report496
    {p : FullProblem} {t : Table} (attached : Attached p.old.state.core.current.ordinary t)
    (a : RawWhereSpan494) (c : RawTailCandidateClaim493) (site : OriginalWhereDigest496)
    (cycle : RootCycle p.old.state p.old.root) :
    checkOriginalWhereReport496 p a c t (.lowerDelayed site) = false ∧
    checkOriginalWhereReport496 p a c t (.lowerReady site) = false := by
  have isRoot := (check_original_where_report_exact496 attached a c .rawRootCycle).mpr cycle
  have val := of_decide_eq_true isRoot
  simp [checkOriginalWhereReport496,val]

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
