import Yulang.I144PositiveRepresentativeC694

namespace Yulang.I144.C694
open C693.GroundSchema (schema declaration)
open C693.GenericFamily (lookup semantics)
open C690.HandlerComposition (operation)
open Core.PresenceGeneration (Comp)
open CommonEffectRecursiveSource (Typing Binding)
open CommonEffectRequestGeneration (Declaration Declarations Permission Computation)
open Yulang.I141.C675 (Resolved)

variable {ds : Declarations Empty} {env : List Output} {a b c : Resolved s}

def onReturn (env : List Output) (a : Output) : List Output :=
  Output.asPure a.value :: env

def armEnv (env : List Output) (a : Output) (d : Declaration Empty)
    (l : Fin d.locals → Closed) : List Output :=
  Output.asPure (.code (close l d.input)) ::
    Output.asPure (.arrow (close l d.output) .empty a.value a.row) :: env

theorem arm_env_exact (env : List Output) (a : Output) (d : Declaration Empty)
    (l : Fin d.locals → Closed) :
    bindings (s := s) (armEnv env a d l) =
      operation (bindings env) ((declaration d).interpret Fin.elim0) (fun j => eval (l j)) a.model := by
  change
    .mono (Yulang.I143.C679.LetEta.pure (eval (close l d.input))) ::
      .mono (Yulang.I143.C679.LetEta.pure (Comp.arrow Common.model
        (Yulang.I143.C679.LetEta.pure (eval (close l d.output))) a.model)) :: bindings env =
      .mono (Yulang.I143.C679.LetEta.pure (d.input.eval Common.model
        (CommonEffectRequestGeneration.localEnv Empty.elim (fun j => eval (l j))))) ::
      .mono (Yulang.I143.C679.LetEta.pure (Comp.arrow Common.model
        (Yulang.I143.C679.LetEta.pure (d.output.eval Common.model
          (CommonEffectRequestGeneration.localEnv Empty.elim (fun j => eval (l j))))) a.model)) :: bindings env
  rw [eval_close,eval_close]

def residual (d : Declaration Empty) (a : Output) : RowCode :=
  .opaqueRow (CommonSignedRows.commonResidual [d.key] a.row.model)

def finishHandler (perm : Permission) (op : Nat) (d : Declaration Empty)
    (hit : ds[op]? = some d) (allowed : perm.allows d.key = true)
    (x : SourceCert (schema ds) env a)
    (ret : SourceCert (schema ds) (onReturn env x.val) b)
    (rep : ReifiedArm (schema ds) (declaration d) c)
    (arm : SourceCert (schema ds) (armEnv env x.val d rep.values) c) :
    Option (SourceCert (schema ds) env (.handler perm op a b c)) := do
  let y ← ret.val.code
  let z ← arm.val.code
  let row := (residual d x.val).join (ret.val.row.join arm.val.row)
  let sig := (declaration d).interpret Fin.elim0
  let nativeArm : Typing (semantics (schema ds) Fin.elim0)
    (operation (bindings env) sig (fun j => eval (rep.values j)) x.val.model) c.embed arm.val.model :=
    arm_env_exact env x.val d rep.values ▸ arm.property
  return ⟨⟨.code (.union y.val z.val),row⟩,
    .handler (signature := sig) (permission := perm) (operated := fun _ => arm.val.model)
      (lookup Fin.elim0 op (declaration d) (lookupSchema d hit)) allowed x.property ret.property
      (fun locals => rep.lift (bindings env) x.val.model locals arm.val.model nativeArm)
      (fun _ => by
        change Common.Subtype (Common.model.union ret.val.model.1 arm.val.model.1)
          (Common.model.union (eval y.val) (eval z.val))
        rw [y.property,z.property]; exact Common.subtype_refl _)
      (fun _ => Common.rowLe_refl _)⟩

end Yulang.I144.C694
