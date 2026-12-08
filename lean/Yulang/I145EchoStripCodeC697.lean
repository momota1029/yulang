import Yulang.I145NamedFlowMixedC697
import Yulang.I145ExistingGroundReadbackC696

/-! Existing return notation for the echo and pure-strip controls.
These comparisons do not add AST cases to the emitter. -/
namespace Yulang.I145.C697.GroundChecks

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I144
open Yulang.I143.C687
open Yulang.I143.C689
open Yulang.I142.C677 (Declarative declaredContext declaredSignatures)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C679.PurePairLet (mono_var)
open C690.HandlerComposition (arm_minima)
open Common (rowEmpty rowJoin)
open CommonSignedRows (commonResidual commonAlgebra embedRow)

def echoCode : CompTerm (Named.Slot Unit) := ⟨.base .bool,.var (.operation 31)⟩

def echoSlots : Unit → Computation := fun _ => pure .bottom

theorem echo_public (out : Computation) :
    Declarative C690.Controls.echo out ↔
      Comp.le Common.model (echoCode.eval Common.model (Named.decode 1 echoSlots)) out :=
  EchoApply.declarative_exact out

theorem echo_actual_single :
    ∃ p ∈ (Yulang.I143.C678.resume C690.Controls.echo).alternatives,
      ∀ out, Yulang.I145.C696.Readback.ExistingGroundUp p out ↔
        Comp.le Common.model (echoCode.eval Common.model (Named.decode 1 echoSlots)) out := by
  obtain ⟨c,member,model⟩ := Yulang.I145.C696.Readback.echo_existing_principal
  exact ⟨c,member,fun out => (model out).symm.trans (echo_public out)⟩

def stripCode : CompTerm (Named.Slot Unit) := .pure (.union (.base .int) (.base .bool))

def external : Computation :=
  (.base .int,rowJoin ((commonAlgebra 1).head 17) rowEmpty)

theorem strip_public (out : Computation) :
    Declarative C690.Controls.strip out ↔
    Comp.le Common.model (stripCode.eval Common.model (Named.decode 1 echoSlots)) out := by
  let s := FixedSend.sig 17 (.base .bool)
  let Γ : List (Binding 1) := [.mono external]
  let bool : Computation := pure (.base .bool)
  let ret : Computation := pure (.base .int)
  let act : CommonEffectRecursiveSource.Expr 1 := .var 0
  have eq := arm_minima [s] Γ .all 0 s rfl rfl act (.var 0) (.lit .bool)
    external ret out (fun _ => bool) (fun _ => mono_var (i := 0) rfl)
    (fun _ => mono_var (i := 0) rfl)
    (fun _ o => CommonEffectRecursiveSource.Typing.lit_iff _ _ _ o)
  change Typing [s] Γ (.handler .all 0 (.var 0) (.var 0) (.lit .bool)) out ↔ _
  refine eq.trans ?_
  have removed : commonResidual [17] external.2 = rowEmpty := by
    change commonResidual [17] (rowJoin ((commonAlgebra 1).head 17) rowEmpty) = rowEmpty
    have simple := Yulang.I145.C697.Emitter.join_empty_right ((commonAlgebra 1).head 17)
    rw [simple,Yulang.I145.C697.Named.residual_head]
    rfl
  have z : rowJoin rowEmpty (rowJoin rowEmpty rowEmpty) = rowEmpty :=
    Yulang.I145.C697.Emitter.join_empty_left _ |>.trans (Yulang.I145.C697.Emitter.join_empty_left _)
  have res :
      C690.HandlerComposition.joinArms s external ret bool =
        stripCode.eval Common.model (Named.decode 1 echoSlots) := by
    have eq : [s.key] = [17] := rfl
    change (CommonSyntax.Layer.union (.base .int) (.base .bool),rowJoin (commonResidual [s.key] external.2)
      (rowJoin rowEmpty rowEmpty)) = _
    rw [eq,removed,z]
    rfl
  exact ⟨fun h => res ▸ h (fun _ => .base .unit),fun h _ => res.symm ▸ h⟩

theorem strip2_public (out : Computation) :
    Declarative C690.Controls.strip2 out ↔
    Comp.le Common.model (stripCode.eval Common.model (Named.decode 1 echoSlots)) out :=
  (StripModels.source_equiv _ _ _ _ out).symm.trans (strip_public out)

theorem two_strips_same_public_models (out : Computation) :
    Declarative C690.Controls.strip out ↔ Declarative C690.Controls.strip2 out :=
  (strip_public out).trans (strip2_public out).symm

#guard (Yulang.I145.C697.Surface.checked echoCode).isSome
#guard (Yulang.I145.C697.Surface.checked stripCode).isSome

end Yulang.I145.C697.GroundChecks
