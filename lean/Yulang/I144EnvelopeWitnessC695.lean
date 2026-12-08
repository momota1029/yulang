import Yulang.I144WitnessJoinLawsC695

namespace Yulang.I144.C695.Concrete
open C694 (Output SourceCert bindings onReturn residual lookupSchema)
open C693.GroundSchema (schema declaration)
open C693.GenericFamily (semantics lookup)
open C694.Envelope (abstractEnv abstractOperation bindings_abstract all_local_typings)
open C694.FiniteCover (frame handler_common_target)
open CommonEffectRecursiveSource (Typing)
open CommonEffectRequestGeneration (Declaration Declarations Permission)
open CommonEffectOutputWeakening (typing_weaken)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)

variable {ds : Declarations Empty} {env : List Output} {a b c : Resolved s}

def assembleEnvelope (perm : Permission) (op : Nat) (d : Declaration Empty)
    (hit : ds[op]? = some d) (allowed : perm.allows d.key = true)
    (input : SourceCert (schema ds) env a)
    (ret : SourceCert (schema ds) (onReturn env input.val) b)
    (arm : SourceCert (schema ds) (abstractEnv env d input.val) c) :
    SourceCert (schema ds) env (.handler perm op a b c) :=
  let sig := (declaration d).interpret Fin.elim0
  let all := [ret.val,arm.val]
  let answer : Output := ⟨.code (joinTypes all),(residual d input.val).join (joinRows all)⟩
  ⟨answer,by
    have frameT : Comp.le Common.model (frame sig input.val.model ret.val.model) answer.model := by
      refine ⟨each_type_below all ret.val (by simp [all]),fun j h => ?_⟩
      exact h.elim Or.inl (fun r => Or.inr (each_row_below all ret.val (by simp [all]) j r))
    have typedAbstract : Typing (semantics (schema ds) Fin.elim0)
        (abstractOperation (bindings env) d input.val.model) c.embed arm.val.model :=
      bindings_abstract env d input.val ▸ arm.property
    have concrete := all_local_typings (semantics (schema ds) Fin.elim0)
      (bindings env) d input.val.model c arm.val.model typedAbstract
    have armAll (l : Fin d.locals → Common.Ty) : Typing (semantics (schema ds) Fin.elim0)
        (C690.HandlerComposition.operation (bindings env) sig l input.val.model) c.embed answer.model :=
      typing_weaken (concrete l) answer.model
        ⟨each_type_below all arm.val (by simp [all]),
         fun j h => Or.inr (each_row_below all arm.val (by simp [all]) j h)⟩
    exact (handler_common_target _ _ perm op a.embed b.embed c.embed sig answer.model
      (lookup Fin.elim0 op (declaration d) (lookupSchema d hit)) allowed).mpr
      ⟨input.val.model,ret.val.model,input.property,ret.property,frameT,armAll⟩⟩

end Yulang.I144.C695.Concrete
