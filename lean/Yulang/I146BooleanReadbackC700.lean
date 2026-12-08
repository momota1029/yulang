import Yulang.I146BooleanClosureC700

/-! Common readback of the actual resolved branch. The eight visible
I-146 comparisons and prior guarded negatives are preserved. -/
namespace Yulang.I146.C700.BoolLedger

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I145.C696.Controls (recordChoice)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Draft Port discardedBad)
open Yulang.I146.C699.Local.ClosedHigher (unifiedDraft unifiedDisplay)
open Yulang.I146.C699.Local.Lexical (normalizeInput normalized_declared_models)
open Yulang.I146.C699.Local.GroundScope (valCode)

def selectedDraft : Program s n → Option (Draft n)
  | .ground i => (unifiedDraft (.ground i)).orElse (fun _ => boolDraft (normalizeInput i))
  | .family i => unifiedDraft (.family (s := s) i)

def display (i : Program s n) : Option (Readback (Port n)) := do
  let draft ← selectedDraft i
  checked draft.allowed draft.code

theorem keeps_selected (i : Program s n) (d : Draft n) (h : unifiedDraft i = some d) :
    selectedDraft i = some d := by
  cases i with
  | ground q => simp [selectedDraft,h]
  | family q => exact h

theorem keeps_display (i : Program s n) (rd : Readback (Port n)) (h : unifiedDisplay i = some rd) :
    display i = some rd := by
  unfold unifiedDisplay at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨draft,ran,pass⟩ := h
  simp [display,keeps_selected _ _ ran,pass]

theorem boolean_branch_readback_exact (i : Input s) (d : Draft n) (rd : Readback (Port n))
    (uncovered : unifiedDraft (Program.ground (n := n) i) = none)
    (found : boolDraft (normalizeInput i) = some d)
    (pass : checked d.allowed d.code = some rd) :
    display (Program.ground (n := n) i) = some rd ∧
    ∀ out, Declarative i out ↔ ∃ ρ, rd.Up s ρ out := by
  refine ⟨by simp [display,selectedDraft,uncovered,found,pass],fun out => ?_⟩
  refine (normalized_declared_models i out).trans ((verified_boolean_draft _ _ found _).trans ?_)
  have models := (checked_contract _ _ _ pass).2.2
  exact ⟨fun ⟨ρ,h⟩ => ⟨ρ,(models _ _ _).mpr h⟩,fun ⟨ρ,h⟩ => ⟨ρ,(models _ _ _).mp h⟩⟩

theorem record_choice_is_now_exact :
    ∃ rd : Readback (Port 1), display (Program.ground (n := 1) recordChoice) = some rd ∧
      ∀ out, Declarative recordChoice out ↔ ∃ ρ, rd.Up 1 ρ out :=
  ⟨_,boolean_branch_readback_exact recordChoice _ _ rfl rfl rfl⟩

def nestedChoice : Input 3 :=
  ⟨[],[⟨.base .int,[712]⟩],.lam (.pair
    (.branch (.var 0) (.pair (.var 0) (.var 1)) (.pair (.lit .unit) (.var 1)))
    (.branch (.var 0) (.branch (.var 0) (.lit .str) (.var 0)) (.lit .int)))⟩

theorem nested_choices_share_one_formal_check :
    ∃ rd : Readback (Port 1), display (Program.ground (n := 1) nestedChoice) = some rd ∧
      ∀ out, Declarative nestedChoice out ↔ ∃ ρ, rd.Up 3 ρ out :=
  ⟨_,boolean_branch_readback_exact nestedChoice _ _ rfl rfl rfl⟩

def wrongGuard : Input 1 := ⟨[],[],.lam (.branch (.lit .int) (.lit .bool) (.lit .unit))⟩

theorem wrong_guard_is_not_read_back :
    display (Program.ground (n := 1) wrongGuard) = none := rfl

theorem wrong_unused_let_is_not_read_back :
    display (Program.ground (n := 1) discardedBad) = none := rfl

theorem wrong_monomorphic_expansion_is_not_read_back :
    display (Program.ground (n := 1) Yulang.I146.C699.Local.Monomorphic.bad) = none := rfl

theorem family_path_unchanged (i : Yulang.I143.C689.SymbolicEntry.Input n) :
    display (Program.family (s := s) i) = unifiedDisplay (Program.family (s := s) i) := rfl

end Yulang.I146.C700.BoolLedger
