import Yulang.I146ActualFusedResumeControlsC703
import Yulang.I146NormalizedScalarC699

/-! A source-only scope for scalar ground handlers. It does not
ask code generation or the public checker whether a source is in
the scope. Successful public witnesses carry an ordinary model proof;
failure is not a refutation. -/
namespace Yulang.I147.C704

open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed Valuation Scheme)
open Yulang.I146.C698.Shared (Readback checked)
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C703.ProgramReader (Published)

structure Public (p : Program s n) where
  readback : Readback (Port n)
  exact : ∀ v out, Typed p v out ↔ Published p v readback out

def Public.scheme {p : Program s n} (r : Public p) : Scheme p :=
  Yulang.I146.C703.ResumePilot.package p r.readback r.exact

theorem Public.scheme_exact {p : Program s n} (r : Public p) (v : Valuation p) (out : Computation) :
    Typed p v out ↔ r.scheme.Up v out :=
  Yulang.I146.C703.ResumePilot.packaging_does_not_change_the_independent_model_set p r.readback r.exact v out

open CommonEffectRequestGeneration (Declaration Declarations)
open Inference (Base)
open Core.PresenceGeneration (TyTerm)

def baseType : TyTerm α → Option Base
  | .base b => some b
  | _ => none

def closedSameBase (d : Declaration Empty) : Bool :=
  d.locals == 0 && (match baseType d.input,baseType d.output with
    | some a,some b => a == b
    | _,_ => false)

def relayOrSameBase (d : Declaration Empty) : Bool :=
  Yulang.I146.C698.Shared.Assembly.Ground.relay d || closedSameBase d

def requestHasBasePayload (d : Declaration Empty) (b : Base) : Bool :=
  Yulang.I146.C698.Shared.Assembly.Ground.relay d ||
    (d.locals == 0 && baseType d.input == some b && (baseType d.output).isSome)

def scalarAction (table : Declarations Empty) (size : Nat) : Resolved s → Bool
  | .var i => decide (i < size)
  | .lit _ | .emptyRecord => true
  | .pair a b => scalarAction table size a && scalarAction table size b
  | .variant _ a => scalarAction table size a
  | .branch (.lit .bool) a b => scalarAction table size a && scalarAction table size b
  | .request op (.lit b) => ((table[op]?).map (requestHasBasePayload · b)).getD false
  | _ => false

def armSource : Resolved s → Bool
  | .lit _ | .app (.var 1) (.var 0) => true
  | _ => false

def handlerDeclaration (d : Declaration Empty) (arm : Resolved s) : Bool :=
  match arm with
  | .lit _ => Yulang.I146.C698.Shared.Assembly.Ground.relay d ||
      (d.locals == 0 && (baseType d.input).isSome && (baseType d.output).isSome)
  | _ => relayOrSameBase d

def scalarScope (i : Input s) : Bool :=
  match i.body with
  | .handler permission op action (.var 0) arm =>
    Yulang.I144.C690.Fragment.ground i &&
      (((i.declarations[op]?).map (fun d => permission.allows d.key && handlerDeclaration d arm)).getD false) &&
      scalarAction i.declarations i.context.length action && armSource arm
  | _ => false

open Yulang.I146.C698.Shared.Assembly.Ground (draft)
open Yulang.I146.C699.Local.GroundScope (checked_ground_arm_principal)

def scalarRead (i : Input s) : Option (Public (Program.ground (n := n) i)) :=
  match ran : draft i with
  | none => none
  | some d =>
    match checkedD : checked d.allowed d.code with
    | none => none
    | some rd => some ⟨rd,fun _ out => checked_ground_arm_principal i d rd ran checkedD out⟩

def priorRead (p : Program s n) (source : Yulang.I146.C703.ResumePilot.admittedScope p = true) : Option (Public p) :=
  match eq : Yulang.I146.C703.FusedReader.read p with
  | none => none
  | some rd => some ⟨rd,by
      obtain ⟨q,ran,all⟩ := Yulang.I146.C703.ResumePilot.source_guard_has_a_real_exact_fused_scheme p source
      rw [eq] at ran
      obtain rfl := Option.some.inj ran.symm
      exact all⟩

theorem priorRead_total (p : Program s n) (source : Yulang.I146.C703.ResumePilot.admittedScope p = true) :
    (priorRead p source).isSome = true := by
  obtain ⟨r,ran,_⟩ := Yulang.I146.C703.ResumePilot.source_guard_has_a_real_exact_fused_scheme p source
  unfold priorRead
  split
  · rename_i no
    rw [no] at ran
    contradiction
  · rfl

open Yulang.I144.C690.Controls (echo strip strip2)

theorem echo_in_scalar_scope : scalarScope echo = true := rfl
theorem strip_in_scalar_scope : scalarScope strip = true := rfl
theorem strip2_in_scalar_scope : scalarScope strip2 = true := rfl

theorem scalar_handler_controls_returned_by_the_actual_checker :
    (scalarRead (n := 1) echo).isSome = true ∧
    (scalarRead (n := 1) strip).isSome = true ∧
    (scalarRead (n := 1) strip2).isSome = true := ⟨rfl,rfl,rfl⟩

end Yulang.I147.C704
