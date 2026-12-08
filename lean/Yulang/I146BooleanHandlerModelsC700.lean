import Yulang.I146BooleanComposedModelsC700

/-! Root Boolean obligations are stable while reopening an operation's
fresh type parameter. The same ledger is necessary in every arm; the
result proof genuinely quantifies over its arbitrary local assignments. -/
namespace Yulang.I146.C700.BoolLedger

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation Declarations Declaration Permission)
open CommonEffectRecursiveSource (Typing)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C698.Shared.Assembly.Ground (Code R joined merged handlerPorts)
open Yulang.I146.C698.Shared.IR (render fromRowTerm)
open Yulang.I146.C699.Local.GroundScope
open Yulang.I146.C699.Local (plug localKey)
open Yulang.I145.C696.Readback (codeSlots)
open Yulang.I144.C690.HandlerComposition (returns operation canonical_action)
open CommonEffectDeclarationInterpretation (interpret)

def armModels (table : Declarations Empty) (Γ : List (Code n)) (sig : Declaration Empty)
    (a : Code n) (z : Plan n) (body : Resolved s) (ρ : Port n → Computation) : Prop :=
  ∀ (locals : Fin (interpret Empty.elim sig).locals → Common.Ty) out,
    Typing (signatures table)
      (operation (arity s ρ Γ) (interpret Empty.elim sig) locals (valCode s ρ a)) body.embed out ↔
      RootOK z.bool ρ ∧ Comp.le Common.model (valCode s ρ z.code) out

theorem reopen_keeps_boolean (σ : Port n → Computation) (j : Nat) (c : Computation) (needed : Bool) :
    RootOK needed (plug σ j c) ↔ RootOK needed σ := Iff.rfl

theorem scoped_arm_models (table : Declarations Empty) (Γ : List (Code n)) (sig : Declaration Empty)
    (action arg cont : Code n) (arm : Plan n) (body : Resolved s) (j : Nat)
    (contextSafe : Env j Γ) (actionSafe : CV j action)
    (ports : handlerPorts sig action j = some (arg,cont))
    (held : localKey j ∉ codeSlots arm.code)
    (through : ∀ ρ, ExactModels table (arg::cont::Γ) body arm ρ)
    (ρ : Port n → Computation) :
    armModels table Γ sig action arm body ρ := by
  intro locals out
  obtain ⟨fresh,argEq,contEq⟩ := opened_arm_matches s ρ sig j actionSafe ports locals
  have locProof := through (plug ρ j fresh) out
  change Typing (signatures table) (.mono (valCode s (plug ρ j fresh) arg) ::
      .mono (valCode s (plug ρ j fresh) cont) :: arity s (plug ρ j fresh) Γ) body.embed out ↔
    RootOK arm.bool (plug ρ j fresh) ∧ Comp.le Common.model (valCode s (plug ρ j fresh) arm.code) out at locProof
  rw [argEq,contEq,earlier_context_unchanged s ρ j fresh Γ contextSafe,
    ground_changed_unused s ρ j fresh arm.code held,reopen_keeps_boolean] at locProof
  exact locProof

theorem handler_models (table : Declarations Empty) (env : List (Code n)) (d : Declaration Empty)
    (op : Nat) (found : table[op]? = some d) (perm : Permission) (allowed : perm.allows d.key = true)
    (act ret arm : Resolved s) (a r z : Plan n) (ρ : Port n → Computation)
    (action : ExactModels table env act a ρ)
    (returned : ExactModels table (.pure a.code.ty :: env) ret r ρ)
    (operated : armModels table env d a.code z arm ρ)
    (after : R n) (printed : render (.minus [d.key] (fromRowTerm a.code.row)) = some after) :
    ExactModels table env (.handler perm op act ret arm)
      ⟨⟨merged r.code.ty z.code.ty,joined after (joined r.code.row z.code.row)⟩, (a.bool || r.bool) || z.bool⟩ ρ := by
  intro out
  have interpretKnown := signature_at table op d found
  have returnMin (R : RootOK r.bool ρ) :=
    minimum_given returned R
  have operationMin (Z : RootOK z.bool ρ) (locals : Fin (interpret Empty.elim d).locals → Common.Ty)
      (o : Computation) := (operated locals o).trans ⟨And.right,fun h => ⟨Z,h⟩⟩
  have all (A : RootOK a.bool ρ) (R : RootOK r.bool ρ) (Z : RootOK z.bool ρ) :=
    ground_handler_join s ρ table _ d op found perm allowed act.embed ret.embed arm.embed a.code r.code z.code
      (minimum_given action A) (returnMin R) (operationMin Z) after printed out
  constructor
  · intro h
    obtain ⟨d',whereD,_,aOut,retOut,actSeen,_,_⟩ := (Typing.handler_iff _ _ _ _ _ _ _ _).mp h
    have aOK := ((action aOut).mp actSeen).1
    have fixed := (canonical_action (signatures table) (arity s ρ env) perm op
      (interpret Empty.elim d) interpretKnown allowed act.embed ret.embed arm.embed
      (valCode s ρ a.code) out (minimum_given action aOK)).mp h
    obtain ⟨rOut,rSeen,arms⟩ := fixed
    have rOK := ((returned rOut).mp rSeen).1
    let locals : Fin (interpret Empty.elim d).locals → Common.Ty := fun _ => .base .unit
    obtain ⟨zOut,zSeen,_⟩ := arms locals
    have zOK := ((operated locals zOut).mp zSeen).1
    exact ⟨(root_or _ _ _).mpr ⟨(root_or _ _ _).mpr ⟨aOK,rOK⟩,zOK⟩,(all aOK rOK zOK).mp h⟩
  · rintro ⟨needs,above⟩
    obtain ⟨ar,zOK⟩ := (root_or _ _ _).mp needs
    obtain ⟨aOK,rOK⟩ := (root_or _ _ _).mp ar
    exact (all aOK rOK zOK).mpr above

end Yulang.I146.C700.BoolLedger
