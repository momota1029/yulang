import AutoWindows667
import RecoveryReject667

namespace Dots.I137.C667.Mask
open Dots.I137.C666

/-- The candidate coordinates, scopes and masks are all derived from raw
source. A separately supplied real same-parse observation is still needed
to claim implementation behavior; this function does not obtain one. -/
def verifySource (path : String) (raw : List UInt8) (snapshot : OriginalWindowGuard.Observation) :
    Option PhysicalPlan := do
  let plan ← autoPlan raw
  let observed ← OriginalWindowGuard.inspectOriginal path raw snapshot
  if plan.spans = view observed then some plan else none

def SourceWritten (path : String) (raw : List UInt8) (s : OriginalWindowGuard.Observation)
    (p : PhysicalPlan) : Prop :=
  PlanWritten raw p ∧
  ∃ t, OriginalWindowGuard.OriginalWritten path raw s t ∧ p.spans = view t

theorem verify_source_exact (path : String) (raw : List UInt8)
    (snap : OriginalWindowGuard.Observation) (p : PhysicalPlan) :
    verifySource path raw snap = some p ↔ SourceWritten path raw snap p := by
  constructor
  · intro h
    unfold verifySource at h
    cases a : autoPlan raw with
    | none => simp [a] at h
    | some q =>
      cases b : OriginalWindowGuard.inspectOriginal path raw snap with
      | none => simp [a,b] at h
      | some t =>
        by_cases c : q.spans = view t
        · have eq : q = p := by simpa [a,b,c] using h
          subst q
          exact ⟨(auto_plan_exact _ _).mp a,t,(OriginalWindowGuard.inspect_original_exact _ _ _ _).mp b,c⟩
        · simp [a,b,c] at h
  · rintro ⟨plan,t,cst,same⟩
    have a := (auto_plan_exact _ _).mpr plan
    have b := (OriginalWindowGuard.inspect_original_exact _ _ _ _).mpr cst
    simp [verifySource,a,b,same]

theorem verified_plan_matches_scoped_agreement (path : String) (raw : List UInt8)
    (snap : OriginalWindowGuard.Observation) (p : PhysicalPlan)
    (h : verifySource path raw snap = some p) :
    scopedAgreement path raw p.window p.opener p.mark p.zones snap = some p.spans := by
  obtain ⟨⟨win,auto,eqPos,openers,o,marks,guard⟩,t,cst,eq⟩ :=
    (verify_source_exact _ _ _ _).mp h
  have prior : IncomingWritten raw := by
    rcases auto with ⟨scope,_⟩|⟨scope,_⟩ <;> exact scope
  exact (scoped_agreement_exact _ _ _ _ _ _ _ _).mpr ⟨prior,win,guard,t,cst,eq⟩

theorem no_known_projection_no_verified_plan (path : String) (raw : List UInt8)
    (snap : OriginalWindowGuard.Observation) (h : snap.recovery = none) :
    verifySource path raw snap = none := by
  cases eq : verifySource path raw snap with
  | none => rfl
  | some p =>
    have yes := verified_plan_matches_scoped_agreement _ _ _ _ eq
    have w := (scoped_agreement_exact _ _ _ _ _ _ _ _).mp yes
    have r := (check_agreement_exact _ _ _ _ _ _ _ _).mpr w.2
    have known := agreement_needs_known_recovery _ _ _ _ _ _ _ _ r
    simp [h] at known

theorem verified_plan_cannot_contain_known_missing (path : String) (raw : List UInt8)
    (snap : OriginalWindowGuard.Observation) (p : PhysicalPlan)
    (h : verifySource path raw snap = some p) (rs : List I137Observer662.Recovery)
    (reports : snap.recovery = some rs) (q : Nat) (owner : Option Nat)
    (collect : ⟨owner,⟨q,q⟩⟩ ∈ rs) :
    ¬(p.window.lo ≤ q ∧ q ≤ p.window.hi) := by
  intro hc
  have a := verified_plan_matches_scoped_agreement _ _ _ _ h
  have b := zero_recovery_in_inclusive_terminal_window_blocks
    path raw p.window p.opener p.mark p.zones snap rs q owner reports collect hc
  rw [b] at a
  contradiction

#print axioms verify_source_exact
#print axioms verified_plan_matches_scoped_agreement
#print axioms no_known_projection_no_verified_plan
#print axioms verified_plan_cannot_contain_known_missing

end Dots.I137.C667.Mask
