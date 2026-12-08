import Yulang.I144PositiveDataC694

namespace Yulang.I144.C694
open C693.GroundSchema (schema declaration)
open C693.GenericFamily (lookup semantics Decl)
open Core.PresenceGeneration (Comp)
open CommonEffectRecursiveSource (Typing)
open CommonEffectOutputWeakening (typing_weaken)
open CommonEffectRequestGeneration (Declaration Declarations)
open Yulang.I141.C675 (Resolved)

variable {ds : Declarations Empty} {env : List Output} {a : Resolved s} {op : Nat}

theorem lookupSchema (d : Declaration Empty) (hit : ds[op]? = some d) :
    (schema ds)[op]? = some (declaration d) := by
  simp [schema,List.getElem?_map,hit]

def payloadHead (s : Nat) (d : Declaration Empty) : RowCode :=
  .opaqueRow (Common.rowJoin ((CommonSignedRows.commonAlgebra s).head d.key)
    (RowInference.keysRow (CommonSignedRows.commonAlgebra s) d.extra))

def requestWith (d : Declaration Empty) (hit : ds[op]? = some d)
    (x : SourceCert (schema ds) env a) (arg : x.val.Code)
    (l : Fin d.locals → Closed) : Option (SourceCert (schema ds) env (.request op a)) := do
  let accept ← sub arg.val (close l d.input)
  let sig := (declaration d).interpret Fin.elim0
  let locals : Fin sig.locals → Common.Ty := fun j => eval (l j)
  let payload : Typing (semantics (schema ds) Fin.elim0) (bindings env) a.embed
      (sig.input locals,x.val.row.model) :=
    typing_weaken x.property _ ⟨by
      change Common.Subtype x.val.model.1 (d.input.eval Common.model
        (CommonEffectRequestGeneration.localEnv Empty.elim (fun j => eval (l j))))
      rw [← eval_close l d.input,← arg.property]
      exact accept.property,Common.rowLe_refl _⟩
  let out := close l d.output
  return ⟨⟨.reflect out,x.val.row.join (payloadHead s d)⟩,
    .request (signature := sig) (locals := locals) (lookup Fin.elim0 op (declaration d) (lookupSchema d hit))
      payload
      (by change Common.Subtype (d.output.eval Common.model
            (CommonEffectRequestGeneration.localEnv Empty.elim (fun j => eval (l j)))) (Shape.reflect out).model
          rw [Shape.reflect_exact]; unfold out; rw [eval_close]; exact Common.subtype_refl _)
      (Common.rowLe_refl _)⟩

def requestOne (cut : Nat) (op : Nat) (x : SourceCert (schema ds) env a) :
    (slot : Option (Declaration Empty)) → ds[op]? = slot →
      Option (SourceCert (schema ds) env (.request op a))
  | none,_ => none
  | some d,hit => do
    let arg ← x.val.code
    let pool := (forPayload arg.val ++ subterms (close (fun _ => .bottom) d.input) ++
      subterms (close (fun _ => .bottom) d.output)).eraseDups
    (choices cut pool d.locals).findSome? (requestWith d hit x arg)

end Yulang.I144.C694
