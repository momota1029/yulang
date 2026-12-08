import Yulang.I146EncodedSelfClosureC700

/-! Representability test for the retained self application. The
demand list is explicit in this test; automatic generation of that
list by the resolved-AST runner remains a separate obligation. -/
namespace Yulang.I146.C700.SelfDemand

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C699.Local.ScalarLambda (formal binder)
open Yulang.I146.C699.Local.GroundScope (valCode)
open Yulang.I146.C700.BoolLedger (root)
open Yulang.I145.C697.Arrow (fnValue)
open Common (rowEmpty)

def oneSelfUse : Call 1 := ⟨formal,0⟩
def oneSelfResult : Code 1 :=
  ⟨.var (.param (.site 0)),.join (.var binder) (.var (.param (.site 0)))⟩
def representedSelf : Code 1 := sealedRoot [oneSelfUse] oneSelfResult

theorem self_calls_classified : authoredForms [oneSelfUse] = some [.bare] := rfl

theorem encoded_simple_self_models (ρ : Port 1 → Computation) :
    valCode 1 ρ representedSelf =
      let a := ρ (.site 0)
      let d := closeRoot (ρ .argument) (selfCalls a)
      fnValue d (selfRow a d) rowEmpty := by
  rw [representedSelf,sealed_root_matches 1 ρ [oneSelfUse] [.bare] oneSelfResult self_calls_classified]
  rfl

theorem explicit_self_plan_checked_exact :
    ∃ r : Readback (Port 1), checked [] representedSelf = some r ∧
      ∀ out, Declarative retainedRootSelf out ↔ ∃ ρ, r.Up 1 ρ out := by
  obtain ⟨r,verified⟩ : ∃ r, checked [] representedSelf = some r := ⟨_,rfl⟩
  have seen := (checked_contract _ _ _ verified).2.2
  refine ⟨r,verified,fun out => (root_self_source_exact out).trans ?_⟩
  constructor
  · rintro ⟨a,raw,res⟩
    let ρ : Port 1 → Computation := fun
      | .argument => raw
      | .site 0 => a
      | _ => (.bottom,rowEmpty)
    refine ⟨ρ,(seen 1 ρ out).mpr ?_⟩
    change Comp.le Common.model (valCode 1 ρ representedSelf) out
    rw [encoded_simple_self_models]
    exact res
  · rintro ⟨ρ,up⟩
    have actual : Comp.le Common.model (valCode 1 ρ representedSelf) out := (seen 1 ρ out).mp up
    rw [encoded_simple_self_models] at actual
    exact ⟨ρ (.site 0),ρ .argument,actual⟩

end Yulang.I146.C700.SelfDemand
