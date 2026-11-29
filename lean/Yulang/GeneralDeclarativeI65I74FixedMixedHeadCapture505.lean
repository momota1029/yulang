import Yulang.GeneralDeclarativeI65I74FiniteDeclaredRosterSearch505
import Yulang.GeneralDeclarativeI65I74BinderEndpointWitness505
import Yulang.GeneralDeclarativeI65I74G06MixedHead499

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (DeepHead)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarations (Declaration)
open CommonRoleOutermostResolver (All₂)
open CandidateTape485 (OriginalRosterCell485)
open RetainedFull445 (FullProblem)
open G06Scope498

/-- Extract the actual authorized native positions of one already supplied
ordered mixed receipt, leaving ordinary checks for its original replay. -/
def nativeTasksOfFixedMixedWires505 (s : GeneralDeclarativeI65.State) :
    List Capture → List Pattern → List G06HeadWire499 → Option (List FixedNativeTask505)
  | [],[],[] => some []
  | _::as,_::ps,.ordinary _::ws =>
    nativeTasksOfFixedMixedWires505 s as ps ws
  | a::as,p::ps,.native lower upper _::ws => do
    let task ← nativeFixedTaskAtIndices505 s a p lower upper
    let tail ← nativeTasksOfFixedMixedWires505 s as ps ws
    pure (task::tail)
  | _,_,_ => none

/-- Authoritative native binders override the caller fallback in this
specific certificate. No unseen binder is implicitly claimed to be bound. -/
def captureWithOrdinaryFallback505 : List (Nat × Capture) → (Nat → Capture) → Nat → Capture
  | [],fallback,n => fallback n
  | (key,value)::rest,fallback,n =>
    if key=n then value else captureWithOrdinaryFallback505 rest fallback n

theorem capture_falls_back_only_when_the_binder_is_not_selected505
    (table : List (Nat × Capture)) (fallback : Nat → Capture) (n : Nat)
    (missing : n ∉ table.map Prod.fst) :
    captureWithOrdinaryFallback505 table fallback n = fallback n := by
  induction table with
  | nil => rfl
  | cons slot rest ih =>
    obtain ⟨key,choice⟩ := slot
    have unequal : key≠n := fun eq => missing (List.mem_cons.mpr (.inl eq.symm))
    have next : n ∉ rest.map Prod.fst :=
      fun seen => missing (List.mem_cons.mpr (.inr seen))
    simpa only [captureWithOrdinaryFallback505,ite_eq_right unequal] using ih next

structure VerifiedFixedMixedCapture505 (s : GeneralDeclarativeI65.State)
    (as : List Capture) (ps : List Pattern) (ws : List G06HeadWire499) where
  capture : Nat → Capture
  passed : checkG06MixedHeadList499 s capture as ps ws = true

/-- A sufficient producer for a fixed mixed list and a supplied ordinary
fallback. The candidate assignment is validated by the entire original
mixed checker, including any ordinary dependency on a native binder.
Failure is not a statement of nonexistence. -/
def readFixedMixedCapture505 (s : GeneralDeclarativeI65.State)
    (as : List Capture) (ps : List Pattern) (ws : List G06HeadWire499)
    (fallback : Nat → Capture) : Option (VerifiedFixedMixedCapture505 s as ps ws) := do
  let tasks ← nativeTasksOfFixedMixedWires505 s as ps ws
  let receipt ← collectFixedNativeBundle505 s tasks
  let table ← readOneNativeBinderAssignment505 s receipt.leaves
  let c := captureWithOrdinaryFallback505 table fallback
  if yes : checkG06MixedHeadList499 s c as ps ws = true
  then some ⟨c,yes⟩ else none

theorem the_fixed_mixed_capture_certificate_replays_the_actual_ordered_original_head505
    {s : GeneralDeclarativeI65.State} {as : List Capture} {ps : List Pattern} {ws : List G06HeadWire499}
    (r : VerifiedFixedMixedCapture505 s as ps ws) :
    All₂ (DeepHead s r.capture) as ps :=
  (exact_g06_mixed_head_list_replays_original_argument_and_pattern_order499 ..).mp ⟨ws,r.passed⟩

theorem fixed_mixed_capture_packet_supplies_old_g05_meaning_in_both_forms505
    {p : FullProblem} (s : SourceLedger502 p) {i ord : Nat} {d : Declaration}
    (cell : OriginalRosterCell485 p i (ord,d))
    {ws : List G06HeadWire499} {fallback : Nat → Capture}
    (yes : (readFixedMixedCapture505 p.old.state.core p.old.root.demand.arguments d.head ws fallback).isSome = true)
    (m : I72.Model) (fit : Fits p.old.state m) :
    LocalVerdict502 s i ord d .rigidMatch ∧ LocalModelEvidence502 s m i ord d .rigidMatch := by
  cases h : readFixedMixedCapture505 p.old.state.core p.old.root.demand.arguments d.head ws fallback with
  | none => simp [h] at yes
  | some r =>
    have original := the_fixed_mixed_capture_certificate_replays_the_actual_ordered_original_head505 r
    exact ⟨⟨cell,r.capture,original⟩,
      ⟨cell,r.capture,GeneralDeclarativeI65.deep_heads_sound original m fit⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
