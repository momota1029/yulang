import Yulang.I146GuardLedgerMeaningC702

/-! The ordinary AST now causes the exact previously un-emitted plan.
The original deferred control is preserved in C701. These are local
checked readbacks, not proofs about an exterior. -/
namespace Yulang.I146.C702.Guard

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Build Call Port)
open Yulang.I146.C698.Shared.Assembly.Ground (Code joined)
open Yulang.I146.C699.Local.GroundScope (valCode)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C701.TreeModel (site callCode)
open Yulang.I146.C701.Covariant.Data (same_model_if_equal_evaluation)
open Yulang.I146.C700.Relocation (closingTrial)
open Yulang.I146.C701.Signed (permittedValue)
open Yulang.I146.C701.Signed.Higher (signedCall moving moving_evaluates capturedCalls signed_seal_exactly_matches_clamp)
open Yulang.I146.C701.Joint (computedGuard guardedSource)
open Yulang.I146.C701.Joint.Computed (guardCalls argumentAfterGuard plannedGuard unsealedGuard
  guard_plan_checked_is_exact_but_not_emitted)
open Yulang.I146.C700.SelfDemand (retainedRootSelf sealedRoot)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I145.C696.Structural (CandidateF)

def actualArgument : Code n :=
  ⟨.var binder,.join (.join (.var binder) (site 0).row) (.var binder)⟩

def actualCalls : List (Call n) := [⟨.pure (.base .unit),0⟩,⟨actualArgument,1⟩]
def actualGuardCode : Code n := (sealedRoot actualCalls (callCode 1)).subst (substitution [0])

theorem actual_guard_produces_the_result_site :
    ∃ st, traverse closingTrial signedCall computedGuard = some ((callCode 1 : Code 1),st) ∧
      st.booleanSites = [0] ∧ st.core.internal.calls = actualCalls ∧
      st.core.internal.next = 2 ∧ st.core.localDemands = [] ∧ st.core.pending = [] :=
  ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem actual_guard_draft_has_its_two_calls :
    draft (n := 1) computedGuard = some ⟨[],actualGuardCode⟩ := rfl

theorem redundant_arm_row_does_not_change_the_argument (s : Nat) (ρ : Port n → Computation) :
    valCode s ρ actualArgument = valCode s ρ argumentAfterGuard := by
  change ((ρ .argument).1,Common.rowJoin (Common.rowJoin (ρ .argument).2 (ρ (.site 0)).2)
      (ρ .argument).2) = ((ρ .argument).1,Common.rowJoin (ρ .argument).2 (ρ (.site 0)).2)
  congr 1
  funext k
  apply propext
  exact ⟨fun q => q.elim id Or.inl,Or.inl⟩

theorem computed_readback_preserves_the_verified_model (s : Nat) (ρ : Port n → Computation) :
    valCode s ρ actualGuardCode = valCode s ρ plannedGuard := by
  have capable : ∀ q ∈ (actualCalls : List (Call n)), permittedValue true q.input.ty = true := by
    intro q hit
    rcases List.mem_cons.mp hit with rfl|rest
    · rfl
    · obtain rfl := List.mem_singleton.mp rest
      rfl
  have capable' : ∀ q ∈ (guardCalls : List (Call n)), permittedValue true q.input.ty = true := by
    intro q hit
    rcases List.mem_cons.mp hit with rfl|rest
    · rfl
    · obtain rfl := List.mem_singleton.mp rest
      rfl
  unfold actualGuardCode plannedGuard unsealedGuard valCode
  rw [← one_owner_equals_the_verified_c701_plan,simultaneous_narrowing_interprets_any_code,
    simultaneous_narrowing_interprets_any_code]
  change valCode s (narrow [0] ρ) (sealedRoot actualCalls (callCode 1)) =
    valCode s (narrow [0] ρ) (sealedRoot guardCalls (callCode 1))
  rw [signed_seal_exactly_matches_clamp _ _ _ _ capable,signed_seal_exactly_matches_clamp _ _ _ _ capable']
  have demand (σ : Port n → Computation) : capturedCalls s σ actualCalls = capturedCalls s σ guardCalls := by
    have mv : moving s σ actualArgument = moving s σ argumentAfterGuard := by
      apply same_model_if_equal_evaluation
      intro x
      rw [moving_evaluates s σ _ rfl,moving_evaluates s σ _ rfl]
      exact redundant_arm_row_does_not_change_the_argument _ _
    change [(moving s σ (.pure (.base .unit)),σ (.site 0)),(moving s σ actualArgument,σ (.site 1))] =
      [(moving s σ (.pure (.base .unit)),σ (.site 0)),(moving s σ argumentAfterGuard,σ (.site 1))]
    rw [mv]
  rw [demand]

theorem actual_computed_guard_returns_every_and_only_typed_result :
    ∃ r : Readback (Port 1), display computedGuard = some r ∧
      ∀ out, Declarative computedGuard out ↔ ∃ ρ, r.Up 1 ρ out := by
  obtain ⟨r,chosen,all,_⟩ := guard_plan_checked_is_exact_but_not_emitted
  obtain ⟨actual,got⟩ : ∃ a : Readback (Port 1), checked [] actualGuardCode = some a := ⟨_,rfl⟩
  have actualContract := (checked_contract _ _ _ got).2.2
  have plannedContract := (checked_contract _ _ _ chosen).2.2
  refine ⟨actual,by rw [display,actual_guard_draft_has_its_two_calls]; exact got,fun out => (all out).trans ?_⟩
  exact exists_congr fun ρ => (plannedContract 1 ρ out).trans
    ((show Comp.le Common.model (valCode 1 ρ plannedGuard) out ↔
          Comp.le Common.model (valCode 1 ρ actualGuardCode) out by
        rw [computed_readback_preserves_the_verified_model]).trans (actualContract 1 ρ out).symm)

def independentGuards : Input 1 :=
  ⟨[],[],.lam (.app (.var 0) (.branch (.app (.var 0) (.lit .unit)) (.var 0)
    (.branch (.app (.var 0) (.lit .bool)) (.var 0) (.var 0))))⟩

theorem both_branch_owners_are_observed_and_printed :
    ∃ c : Code 1, ∃ st, traverse closingTrial signedCall independentGuards = some (c,st) ∧
      st.booleanSites = [0,1] ∧ st.core.internal.calls.map Call.site = [0,1,2] ∧
      st.core.internal.next = 3 ∧ ∃ r : Readback (Port 1), display independentGuards = some r :=
  ⟨_,_,rfl,rfl,rfl,rfl,_,rfl⟩

def freeValueGuard : Input 1 := ⟨[],[],.lam (.branch (.var 0) (.lit .unit) (.lit .unit))⟩

theorem a_binder_is_not_a_call_result_owner :
    CandidateF (.ground (n := 1) freeValueGuard) ∧ display (n := 1) freeValueGuard = none :=
  ⟨by decide +kernel,rfl⟩

theorem old_self_application_keeps_its_checked_readback :
    display (n := 1) retainedRootSelf = Yulang.I146.C701.Joint.display retainedRootSelf := rfl

theorem old_literal_guard_keeps_its_checked_readback :
    display (n := 1) guardedSource = Yulang.I146.C701.Joint.display guardedSource := rfl

end Yulang.I146.C702.Guard
