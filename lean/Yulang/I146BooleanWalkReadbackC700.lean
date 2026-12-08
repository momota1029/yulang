import Yulang.I146BooleanFullClosureC700
import Yulang.I146GroundScopeControlsC699

/-! Default fallback to the single constrained scalar walk. Modified
handler sources exercise a fresh relay parameter, precise permission,
and a captured Boolean formal under two intervening bindings. -/
namespace Yulang.I146.C700.BoolLedger

open CommonEffectRequestGeneration (Computation Declaration)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Draft Port discardedBad)
open Yulang.I146.C699.Local.ClosedHigher (unifiedDraft unifiedDisplay)
open Yulang.I146.C699.Local.Lexical (normalizeInput normalized_declared_models)

def constrainedDraft : Program s n → Option (Draft n)
  | .ground i => (unifiedDraft (.ground i)).orElse (fun _ => walkDraft (normalizeInput i))
  | .family i => unifiedDraft (.family (s := s) i)

def constrainedDisplay (i : Program s n) : Option (Readback (Port n)) := do
  let d ← constrainedDraft i
  checked d.allowed d.code

theorem constrained_keeps_existing (i : Program s n) (r : Readback (Port n))
    (published : unifiedDisplay i = some r) : constrainedDisplay i = some r := by
  unfold unifiedDisplay at published
  simp only [bind,Option.bind_eq_some_iff] at published
  obtain ⟨d,ran,hit⟩ := published
  have selected : constrainedDraft i = some d := by
    cases i with
    | ground x => simp [constrainedDraft,ran]
    | family x => exact ran
  simp [constrainedDisplay,selected,hit]

theorem actual_walk_readback_models (i : Input s) (d : Draft n) (r : Readback (Port n))
    (old : unifiedDraft (Program.ground (n := n) i) = none)
    (ran : walkDraft (normalizeInput i) = some d)
    (hit : checked d.allowed d.code = some r) :
    constrainedDisplay (Program.ground (n := n) i) = some r ∧
      ∀ out, Declarative i out ↔ ∃ ρ, r.Up s ρ out := by
  refine ⟨by simp [constrainedDisplay,constrainedDraft,old,ran,hit],fun out => ?_⟩
  refine (normalized_declared_models _ _).trans ((checked_walk_draft_models _ _ ran _).trans ?_)
  have seen := (checked_contract _ _ _ hit).2.2
  exact ⟨fun ⟨ρ,h⟩ => ⟨ρ,(seen _ _ _).mpr h⟩,fun ⟨ρ,h⟩ => ⟨ρ,(seen _ _ _).mp h⟩⟩

def relay : Declaration Empty := ⟨1,728,[],.var (.inr 0),.var (.inr 0)⟩

def rootConditionInRelay : Input 3 :=
  ⟨[relay],[],.lam (.handler (.only [728]) 0 (.request 0 (.lit .bool)) (.var 0)
    (.branch (.var 2) (.app (.var 1) (.var 0)) (.lit .int)))⟩

def deniedRelay : Input 3 :=
  {rootConditionInRelay with body := .lam (.handler (.only []) 0 (.request 0 (.lit .bool)) (.var 0)
    (.branch (.var 2) (.app (.var 1) (.var 0)) (.lit .int)))}

def armLocalAsGuard : Input 3 :=
  {rootConditionInRelay with body := .lam (.handler (.only [728]) 0 (.request 0 (.lit .bool)) (.var 0)
    (.branch (.var 0) (.app (.var 1) (.var 0)) (.lit .int)))}

def computedAlias : Input 2 :=
  ⟨[],[],.lam (.letE (.branch (.var 0) (.var 0) (.var 0))
    (.fst (.pair (.branch (.var 0) (.var 1) (.lit .unit)) (.lit .bool))))⟩

def nestedRecord : Input 1 :=
  ⟨[],[],.lam (.field 55 (.record 55 (.branch (.var 0) (.lit .bool) (.lit .str)) .emptyRecord))⟩

theorem actual_relay_arm_bool_exact :
    ∃ r : Readback (Port 1), constrainedDisplay (Program.ground (n := 1) rootConditionInRelay) = some r ∧
      ∀ out, Declarative rootConditionInRelay out ↔ ∃ ρ, r.Up 3 ρ out :=
  ⟨_,actual_walk_readback_models rootConditionInRelay _ _ rfl rfl rfl⟩

theorem actual_computed_alias_exact :
    ∃ r : Readback (Port 1), constrainedDisplay (Program.ground (n := 1) computedAlias) = some r ∧
      ∀ out, Declarative computedAlias out ↔ ∃ ρ, r.Up 2 ρ out :=
  ⟨_,actual_walk_readback_models computedAlias _ _ rfl rfl rfl⟩

theorem actual_nested_record_exact :
    ∃ r : Readback (Port 1), constrainedDisplay (Program.ground (n := 1) nestedRecord) = some r ∧
      ∀ out, Declarative nestedRecord out ↔ ∃ ρ, r.Up 1 ρ out :=
  ⟨_,actual_walk_readback_models nestedRecord _ _ rfl rfl rfl⟩

theorem archived_record_still_exact :
    ∃ r : Readback (Port 1), constrainedDisplay (Program.ground (n := 1) Yulang.I145.C696.Controls.recordChoice) = some r ∧
      ∀ out, Declarative Yulang.I145.C696.Controls.recordChoice out ↔ ∃ ρ, r.Up 1 ρ out :=
  ⟨_,actual_walk_readback_models Yulang.I145.C696.Controls.recordChoice _ _ rfl rfl rfl⟩

theorem no_permission_no_draft : constrainedDisplay (Program.ground (n := 1) deniedRelay) = none := rfl
theorem no_local_argument_specialization : constrainedDisplay (Program.ground (n := 1) armLocalAsGuard) = none := rfl
theorem guarded_mono_stays_guarded :
    constrainedDisplay (Program.ground (n := 1) Yulang.I146.C699.Local.Monomorphic.bad) = none := rfl
theorem bad_unused_stays_unselected : constrainedDisplay (Program.ground (n := 1) discardedBad) = none := rfl

end Yulang.I146.C700.BoolLedger
