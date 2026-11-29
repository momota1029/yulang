import Yulang.GeneralDeclarativeI65I74FixedNativeBundle505
import Yulang.GeneralDeclarativeI65I74SourceSupplyGoal502

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Binding DeepHead)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (normalize)
open CommonRoleOutermostResolver (All₂)
open CandidateTape485 (OriginalRosterCell485)
open RetainedFull445 (FullProblem)
open G06Scope498

theorem fixed_authored_reads_assemble_original_deep_heads505
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture)
    (windows : List (FixedAuthoredNativeTask505 s))
    (h : ∀ request ∈ windows, ∃ leaves, Nonempty (DeepRead s c false (normalize request.written)
      request.window.lower.endpoint request.window.upper.endpoint leaves)) :
    All₂ (DeepHead s c) (windows.map FixedAuthoredNativeTask505.original)
      (windows.map FixedAuthoredNativeTask505.written) := by
  induction windows with
  | nil => exact .nil
  | cons w rest ih =>
    obtain ⟨_,⟨native⟩⟩ := h w List.mem_cons_self
    exact .cons (.declared w.window native)
      (ih (fun r used => h r (List.mem_cons_of_mem _ used)))

/-- An authored native choice for every original argument of one exact
registered cell. Both ordered lists are pinned, not chosen by the check. -/
structure FixedDeclaredRoster505 (p : FullProblem) (i ord : Nat) (d : Declaration) where
  roster : OriginalRosterCell485 p i (ord,d)
  windows : List (FixedAuthoredNativeTask505 p.old.state.core)
  argumentOrder : windows.map FixedAuthoredNativeTask505.original = p.old.root.demand.arguments
  writtenOrder : windows.map FixedAuthoredNativeTask505.written = d.head

def checkFixedDeclaredRoster505 {p : FullProblem} {i ord : Nat} {d : Declaration}
    (plan : FixedDeclaredRoster505 p i ord d) : Bool :=
  checkFixedNativeBundle505 p.old.state.core (plan.windows.map FixedAuthoredNativeTask505.toTask)

theorem a_verified_fixed_declared_roster_has_the_original_rigid_match505
    {p : FullProblem} {i ord : Nat} {d : Declaration}
    (plan : FixedDeclaredRoster505 p i ord d)
    (yes : checkFixedDeclaredRoster505 plan = true) :
    HasRigidMatch502 p d := by
  obtain ⟨c,each⟩ :=
    (fixed_authored_windows_share_one_capture_exactly_when_the_bundle_accepts505
      p.old.state.core plan.windows).mp yes
  have heads := fixed_authored_reads_assemble_original_deep_heads505 p.old.state.core c plan.windows each
  rw [plan.argumentOrder,plan.writtenOrder] at heads
  exact ⟨c,heads⟩

theorem a_verified_fixed_declared_roster_has_the_actual_g05_local_source_verdict505
    {p : FullProblem} (s : SourceLedger502 p) {i ord : Nat} {d : Declaration}
    (plan : FixedDeclaredRoster505 p i ord d) (yes : checkFixedDeclaredRoster505 plan = true) :
    LocalVerdict502 s i ord d .rigidMatch :=
  ⟨plan.roster,a_verified_fixed_declared_roster_has_the_original_rigid_match505 plan yes⟩

/-- The actual G05 head interpretation follows in every old Fits; no
retained equation and no mutually feasible ordinary mixed read is assumed. -/
theorem a_verified_fixed_declared_roster_has_the_actual_g05_model_evidence505
    {p : FullProblem} (s : SourceLedger502 p) {i ord : Nat} {d : Declaration}
    (plan : FixedDeclaredRoster505 p i ord d) (yes : checkFixedDeclaredRoster505 plan = true)
    (m : I72.Model) (fit : Fits p.old.state m) :
    LocalModelEvidence502 s m i ord d .rigidMatch := by
  obtain ⟨c,heads⟩ := a_verified_fixed_declared_roster_has_the_original_rigid_match505 plan yes
  exact ⟨plan.roster,c,GeneralDeclarativeI65.deep_heads_sound heads m fit⟩

theorem a_verified_fixed_declared_roster_has_g05_evidence_in_every_full_fit505
    {p : FullProblem} (s : SourceLedger502 p) {i ord : Nat} {d : Declaration}
    (plan : FixedDeclaredRoster505 p i ord d) (yes : checkFixedDeclaredRoster505 plan = true)
    (m : I72.Model) (fit : FitsFull p.state m) :
    LocalModelEvidence502 s m i ord d .rigidMatch :=
  a_verified_fixed_declared_roster_has_the_actual_g05_model_evidence505 s plan yes m fit.1

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
