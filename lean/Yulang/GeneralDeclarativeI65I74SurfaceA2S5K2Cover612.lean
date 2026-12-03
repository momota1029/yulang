import Yulang.GeneralDeclarativeI65I74SurfaceA2S5K2Observation612

/-! Reuse a physical root/field observation through the exact same
finite-cover decision and stop payload. No Boolean value or field
step is accepted from outside at the public file entry. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.OnePrep612
open SurfaceA2Goal594 S1 S1.File596 S4 S5 Routed611 PreHead DemandGate
open Yulang.I107FixedGoals550

def coverFromObservation (obs : RootObservation) : Option (Option Bool) := do
  let root ← obs.root
  match root with
  | none => return none
  | some _ =>
    let field ← obs.field
    return some field.isSome

def decisionFromObservation (obs : RootObservation) : Option (Option Bool) :=
  (coverFromObservation obs).map
    (Option.map fun edge => finiteCoverReturn551 (n := 1) (fun _ _ => edge) 0)

def guardFromObservation (p : Prepared) (q : Nat) (obs : RootObservation) :
    Option GuardedOutcome := do
  let check ← decisionFromObservation obs
  match check with
  | some true => do
    let some (d,seen) ← obs.root | none
    let some step ← obs.field | none
    return .stopsAtRecursiveRoot d seen step
  | none | some false =>
    let old ← ordinaryProbeUsing p q
    return .ordinaryProbe old

def onePreparedGuard (p : Prepared) (q : Nat) : Option GuardedOutcome :=
  guardFromObservation p q (observeUsing p q)

theorem shared_cover_keeps_the_original_exact_nested_option
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    coverFromObservation (observeUsing p q) = readCoverBit b q := by
  simp only [coverFromObservation,readCoverBit,
    shared_root_observation_projects_to_the_actual_original_root ready,
    shared_field_observation_projects_to_the_actual_original_field ready] <;> rfl

theorem shared_decision_runs_the_same_finite_cover_check
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    decisionFromObservation (observeUsing p q) = checkRoot b q := by
  simp only [decisionFromObservation,checkRoot,shared_cover_keeps_the_original_exact_nested_option ready]

theorem preparing_once_preserves_k2_stop_payload_and_fallback_trace
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    onePreparedGuard p q = guardOriginalFirstProbe b q := by
  simp only [onePreparedGuard,guardFromObservation,guardOriginalFirstProbe,
    shared_decision_runs_the_same_finite_cover_check ready,
    shared_root_observation_projects_to_the_actual_original_root ready,
    shared_field_observation_projects_to_the_actual_original_field ready,
    shared_ordinary_probe_preserves_the_actual_original_trace ready] <;> rfl

theorem observable_failure_and_genuine_absence_remain_distinct
    {b : ByteArray} {q : Nat} {p : Prepared} {ss : List Seat}
    (ready : rosterOriginal b q = some (p,ss)) :
    ((observeUsing p q).root = none ↔ readOriginalDemandRoot b q = none) ∧
      ((observeUsing p q).root = some none ↔ readOriginalDemandRoot b q = some none) ∧
      ((observeUsing p q).field = none ↔ readField b q = none) ∧
      ((observeUsing p q).field = some none ↔ readField b q = some none) := by
  simp [shared_root_observation_projects_to_the_actual_original_root ready,
    shared_field_observation_projects_to_the_actual_original_field ready] <;> rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.OnePrep612
