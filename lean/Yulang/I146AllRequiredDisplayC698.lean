import Yulang.I146HigherAssemblyC698

/-! All named I-146 §3 controls use the same checked internal display.
The independent archived proof of both identifies the ordinary scheme
in both directions; the emitter gets only the actual resolved program. -/
namespace Yulang.I146.C698.Shared.Assembly

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative Input)
open Yulang.I144
open C690.Controls (both echo strip strip2)
open C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I145.C696.Readback (cleanCode cleanCode_eval)
open Yulang.I145.C697

def liftBatch : Batch.Name → Name (Port 1)
  | .operation d => .operation d
  | .parameter .cap => .param .argument
  | .parameter (.item i) => .param (.site (2*i+1))
  | .parameter (.ignored i) => .param (.site (2*i))

def splitEnv (ρ : Port 1 → Computation) : Batch.Slot → Computation
  | .cap => ρ .argument
  | .item i => ρ (.site (2*i+1))
  | .ignored i => ρ (.site (2*i))

def gatherEnv (ρ : Batch.Slot → Computation) : Port 1 → Computation
  | .argument => ρ .cap
  | .site i => if i % 2 = 0 then ρ (.ignored (i/2)) else ρ (.item (i/2))
  | _ => (.bottom,Common.rowEmpty)

theorem gather_split_inverse (ρ : Batch.Slot → Computation) :
    splitEnv (gatherEnv ρ) = ρ := by
  funext v
  cases v with
  | cap => rfl
  | item i =>
    have halve : (2 * i + 1) / 2 = i := by omega
    simp [splitEnv,gatherEnv,halve]
  | ignored i =>
    have even : (2 * i) % 2 = 0 := by omega
    have halve : (2 * i) / 2 = i := by omega
    simp [splitEnv,gatherEnv,even,halve]

theorem lift_batch_eval (ρ : Port 1 → Computation) :
    decode 1 ρ ∘ liftBatch = Named.decode 1 (splitEnv ρ) := by
  funext x
  cases x with
  | operation d => rfl
  | parameter s => cases s <;> rfl

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem both_out_has_materialized_captures :
    ∃ (d : Draft 1) (rd : Readback (Port 1)),
      finalDraft (Program.ground (n := 1) both) = some d ∧ checked d.allowed d.code = some rd ∧
        cleanCode d.code = (Batch.code [false,true]).rename liftBatch :=
  ⟨_,_,rfl,rfl,rfl⟩

theorem checked_both_actual_models :
    ∃ (rd : Readback (Port 1)) (p : C691.Scheme (Program.ground (n := 1) both)),
      combinedDisplay (Program.ground (n := 1) both) = some rd ∧
      p ∈ (C691.run (Program.ground (n := 1) both)).results ∧
      ∀ out, (Declarative both out ↔ ∃ env, rd.Up 1 env out) ∧
        (p.Up () out ↔ ∃ env, rd.Up 1 env out) := by
  obtain ⟨d,rd,built,checkedOut,code⟩ := both_out_has_materialized_captures
  obtain ⟨p,mem,principal⟩ := Batch.compares_actual_principal_both
  have decision : combinedDisplay (Program.ground (n := 1) both) = some rd := by
    simp [combinedDisplay,built,checkedOut]
  refine ⟨rd,p,decision,mem,fun out => ?_⟩
  have read := (checked_contract d.allowed d.code rd checkedOut).2.2
  have same : Batch.ReadModels [false,true] out ↔ ∃ env, rd.Up 1 env out := by
    constructor
    · rintro ⟨env,okay⟩
      refine ⟨gatherEnv env,(read 1 _ _).mpr ?_⟩
      rw [← cleanCode_eval d.code,code,CompTerm.eval_rename,lift_batch_eval,gather_split_inverse]
      exact okay
    · rintro ⟨env,okay⟩
      have unfolded := (read 1 env out).mp okay
      rw [← cleanCode_eval d.code,code,CompTerm.eval_rename,lift_batch_eval] at unfolded
      exact ⟨splitEnv env,unfolded⟩
  exact ⟨(Batch.exact_public_code false [true] out).trans same,(principal out).symm.trans same⟩

theorem family_combined_display (i : Yulang.I143.C689.SymbolicEntry.Input n) :
    combinedDisplay (Program.family (s := s) i) = presentation i.table i.ast := rfl

theorem scalar_ground_combined {i : Input s} {d : Draft n} (found : Ground.draft i = some d) :
    combinedDisplay (Program.ground (n := n) i) = programDisplay (Program.ground (n := n) i) := by
  simp [combinedDisplay,programDisplay,finalDraft,programDraft,found]

theorem echo_strip_preserved :
    combinedDisplay (Program.ground (n := 1) echo) = programDisplay (Program.ground echo) ∧
    combinedDisplay (Program.ground (n := 1) strip) = programDisplay (Program.ground strip) ∧
    combinedDisplay (Program.ground (n := 1) strip2) = programDisplay (Program.ground strip2) :=
  ⟨rfl,rfl,rfl⟩

#guard (combinedDisplay (Program.ground (n := 1) both)).isSome
#guard (combinedDisplay (Program.ground (n := 1) echo)).isSome
#guard (combinedDisplay (Program.ground (n := 1) strip)).isSome
#guard (combinedDisplay (Program.ground (n := 1) strip2)).isSome
#guard (combinedDisplay (Program.ground (n := 1) C690.Controls.echoBad)).isNone
#guard (combinedDisplay (Program.family (s := 1) C690.Controls.send)).isSome
#guard (combinedDisplay (Program.family (s := 1) C693.Structural.RecordGap.raw)).isSome
#guard (combinedDisplay (Program.family (s := 1) C692.PolyControls.escapingInput)).isSome
#guard (combinedDisplay (Program.family (s := 1) Yulang.I145.C697.Tail.Actual.input)).isSome
#guard (combinedDisplay (Program.family (s := 1) noPermission)).isNone

end Yulang.I146.C698.Shared.Assembly
