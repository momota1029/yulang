import Yulang.I146ScalarAbstractionControlsC699

/-! Reuse the same generic evaluation, closure accounting, and final
checker at a closed top-level expression. No invented outer lambda,
scalars, types or fixtures are added as inference inputs. -/
namespace Yulang.I146.C699.Local.ClosedHigher

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft base)
open Yulang.I146.C698.Shared.Assembly.Ground (external)
open Yulang.I145.C696.Readback (codeSlots)
open Yulang.I146.C699.Local.Higher (Val)
open Yulang.I146.C699.Local.Seed.Covariant (evaluate reify closeCovariant)
open Yulang.I146.C699.Local.Lexical (normalizeInput)
open Yulang.I146.C699.Local.ScalarLambda (withScalarAbstraction)
open Yulang.I146.C699.Local.Monomorphic (scalars ident twiceBody let_calls_minimum)

def closedDraft (i : Input s) : Option (Draft n) := do
  let env := i.context.map (Val.code ∘ external)
  let fuel := Yulang.I146.C698.Shared.Assembly.Higher.termSize i.body * 4 + 4
  let (v,state) ← evaluate i.declarations closeCovariant fuel env i.body ⟨base,0,[],[],[]⟩
  let (c,done) ← reify i.declarations closeCovariant fuel v state
  if done.pending.isEmpty && done.active.isEmpty && done.localDemands.isEmpty && done.internal.calls.isEmpty &&
    !(codeSlots c).any (fun k => match k with | .param _ => true | _ => false) then
    return ⟨[],c⟩
  else none

def unifiedDraft : Program s n → Option (Draft n)
  | .ground i => (withScalarAbstraction (.ground i)).orElse (fun _ => closedDraft (normalizeInput i))
  | .family i => withScalarAbstraction (.family (s := s) i)

def unifiedDisplay (i : Program s n) : Option (Readback (Port n)) := do
  let d ← unifiedDraft i
  checked d.allowed d.code

theorem unified_keeps_previously_visible (i : Program s n) (rd : Readback (Port n))
    (old : Yulang.I146.C699.Local.ScalarLambda.display i = some rd) :
    unifiedDisplay i = some rd := by
  unfold Yulang.I146.C699.Local.ScalarLambda.display at old
  simp only [bind,Option.bind_eq_some_iff] at old
  obtain ⟨d,r,h⟩ := old
  have kept : unifiedDraft i = some d := by
    cases i with
    | ground x => simp [unifiedDraft,r]
    | family x => exact r
  simp [unifiedDisplay,kept,h]

open Yulang.I145.C696.Controls (polyId)

def polyCode : Draft 1 := ⟨[],.pure (.pair (.base .int) (.base .bool))⟩

theorem actual_polymorphic_id_draft :
    unifiedDraft (Program.ground (n := 1) polyId) = some polyCode := rfl

theorem actual_polymorphic_id_exact :
    ∃ rd : Readback (Port 1), unifiedDisplay (Program.ground (n := 1) polyId) = some rd ∧
    ∀ out, Declarative polyId out ↔ ∃ ρ, rd.Up 1 ρ out := by
  obtain ⟨rd,shown⟩ : ∃ rd, checked polyCode.allowed polyCode.code = some rd := ⟨_,rfl⟩
  have all := (checked_contract _ _ _ shown).2.2
  refine ⟨rd,by simp [unifiedDisplay,actual_polymorphic_id_draft,shown],fun out => ?_⟩
  change CommonEffectRecursiveSource.Typing [] [] (.letE ident.embed twiceBody.embed) out ↔ _
  refine (let_calls_minimum [] out).trans ?_
  exact ⟨fun h => ⟨fun _ => (.bottom,Common.rowEmpty),(all 1 _ _).mpr h⟩,
    fun ⟨ρ,h⟩ => (all 1 ρ _).mp h⟩

theorem unified_does_not_reintroduce_monomorphic_failure :
    unifiedDisplay (Program.ground (n := 1) Yulang.I146.C699.Local.Monomorphic.bad) = none := rfl

theorem unified_does_not_erase_invalid_let_rhs :
    unifiedDisplay (Program.ground (n := 1) Yulang.I146.C698.Shared.Assembly.discardedBad) = none := rfl

end Yulang.I146.C699.Local.ClosedHigher
