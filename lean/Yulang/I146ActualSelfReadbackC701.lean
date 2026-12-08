import Yulang.I146RetainedCallWalkC701

/-! Exact all-model readback of the previously uncovered real source.
The compiled request list is an output of the ordinary constructor walk. -/
namespace Yulang.I146.C701.Walk

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C700.SelfDemand
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C700.Profile (dataFirst)

theorem actual_retained_draft :
    retainedDraft (n := 1) retainedRootSelf = some ⟨[],representedSelf⟩ := rfl

theorem actual_retained_display :
    ∃ r : Readback (Port 1), retainedDisplay retainedRootSelf = some r ∧
      ∀ out, Declarative retainedRootSelf out ↔ ∃ ρ, r.Up 1 ρ out := by
  obtain ⟨r,checkedHere,exactHere⟩ := explicit_self_plan_checked_exact
  exact ⟨r,by simpa only [retainedDisplay,actual_retained_draft,bind,
    Option.bind_some] using checkedHere,exactHere⟩

def mixedRetained : Input 1 :=
  ⟨[],[],.lam (.pair (.app (.var 0) (.var 0)) (.app (.var 0) (.lit .int)))⟩

def viaLexicalAlias : Input 1 :=
  ⟨[],[],.lam (.app (.lam (.app (.var 1) (.var 0))) (.var 0))⟩

def compoundRetained : Input 1 :=
  ⟨[],[],.lam (.app (.var 0) (.pair (.var 0) (.lit .bool)))⟩

theorem mixed_allocates_two_fresh_sites :
    (walk Yulang.I146.C699.Local.localArrow retainedCall mixedRetained (n := 1)).map
      (fun (_,b) => (b.next,b.calls.map (·.site),authoredForms b.calls)) =
      some (2,[0,1],some [.bare,.independent]) := rfl

theorem compound_remains_unselected :
    retainedDisplay (n := 1) compoundRetained = none := rfl

def preview (i : Program s n) : Option (Readback (Port n)) :=
  (dataFirst i).orElse (fun _ => match i with
    | .ground g => retainedDisplay g
    | .family _ => none)

theorem preview_preserves_already_selected (i : Program s n) (r : Readback (Port n))
    (selected : dataFirst i = some r) : preview i = some r := by
  simp [preview,selected,Option.orElse]

theorem preview_selects_real_self :
    ∃ r : Readback (Port 1), preview (.ground retainedRootSelf) = some r ∧
      ∀ out, Declarative retainedRootSelf out ↔ ∃ ρ, r.Up 1 ρ out := by
  obtain ⟨r,computed,meaning⟩ := actual_retained_display
  have old : dataFirst (Program.ground (n := 1) retainedRootSelf) = none := rfl
  exact ⟨r,by simp [preview,old,Option.orElse,computed],meaning⟩

end Yulang.I146.C701.Walk
