import Yulang.I144EnvelopeBoundaryC694

namespace Yulang.I144.C694.Envelope
open CommonEffectDeclarationInterpretation (interpret)
open CommonEffectRecursiveSource (Binding Typing)
open CommonEffectRequestGeneration (Declaration Declarations)
open C690.HandlerComposition (operation)
open C693.GenericFamily (semantics)
open C693.GroundSchema (schema)
open Yulang.I141.C675 (Resolved)

def abstractEnv (env : List Output) (d : Declaration Empty) (act : Output) : List Output :=
  Output.asPure (.code (hull true d.input)) ::
  Output.asPure (.arrow (hull false d.output) .empty act.value act.row) :: env

theorem bindings_abstract (env : List Output) (d : Declaration Empty) (act : Output) :
    bindings (s := s) (abstractEnv env d act) = abstractOperation (bindings env) d act.model :=
  rfl

def UniversalWitness (ds : Declarations Empty) (env : List Output) (d : Declaration Empty)
    (act : Output) (arm : Resolved s) :=
  {out : Output // ∀ l, Typing (semantics (schema ds) Fin.elim0)
    (operation (bindings env) (interpret Empty.elim d) l act.model) arm.embed out.model}

def promote {ds : Declarations Empty} {env : List Output} {d : Declaration Empty}
    {act : Output} {arm : Resolved s} :
    SourceCert (schema ds) (abstractEnv env d act) arm → UniversalWitness ds env d act arm
  | ⟨out,typed⟩ => ⟨out,by
    rw [bindings_abstract] at typed
    exact all_local_typings (semantics (schema ds) Fin.elim0) (bindings env) d act.model arm _ typed⟩

def universalProbe (ds : Declarations Empty) (env : List Output) (d : Declaration Empty)
    (act : Output) (arm : Resolved s) (pool : List Closed) (cut credit : Nat)
    (policy : Policy.ReifiedPolicy ds s) :
    Nat × Option (UniversalWitness ds env d act arm) :=
  let check := Policy.verifyWith ds policy cut pool (abstractEnv env d act) arm
  let raw := check.first credit
  (raw.1,raw.2.map promote)

theorem credit_respected (ds : Declarations Empty) (env : List Output) (d : Declaration Empty)
    (act : Output) (arm : Resolved s) (pool : List Closed) (cut credit : Nat)
    (policy : Policy.ReifiedPolicy ds s) :
    (universalProbe ds env d act arm pool cut credit policy).1 ≤ credit :=
  Search.first_decreases (Policy.verifyWith ds policy cut pool (abstractEnv env d act) arm) credit

theorem positive_at_each_assignment (ds : Declarations Empty) (env : List Output)
    (d : Declaration Empty) (act : Output) (arm : Resolved s) (pool : List Closed) (cut credit : Nat)
    (policy : Policy.ReifiedPolicy ds s) (p : UniversalWitness ds env d act arm)
    (_found : (universalProbe ds env d act arm pool cut credit policy).2 = some p)
    (l : Fin d.locals → Common.Ty) :
    Typing (semantics (schema ds) Fin.elim0)
      (operation (bindings env) (interpret Empty.elim d) l act.model) arm.embed p.val.model :=
  p.property l

namespace Controls

def noEffect : Output := .asPure (.code (.base .unit))

def invariantResult :=
  universalProbe [RepresentativeObstruction.authored] [] RepresentativeObstruction.authored
    noEffect RepresentativeObstruction.body templates 2 0 reifyArm

def tiedResult :=
  universalProbe [Yulang.I143.C687.EchoApply.declaration] [] Yulang.I143.C687.EchoApply.declaration
    noEffect echoArm templates 2 10 reifyArm

theorem tied_miss_for_every_credit (c : Nat) :
    (universalProbe [Yulang.I143.C687.EchoApply.declaration] [] Yulang.I143.C687.EchoApply.declaration
      noEffect echoArm templates 2 c reifyArm).2 = none := by
  let d := Yulang.I143.C687.EchoApply.declaration
  unfold universalProbe
  cases h : ((Policy.verifyWith [d] reifyArm 2 templates (abstractEnv [] d noEffect) echoArm).first c).2 with
  | none => exact congrArg (Option.map promote) h
  | some p =>
    have absent := linked_abstract_impossible (semantics (schema [d]) Fin.elim0) [] noEffect.model p.val.model
    exact (absent (bindings_abstract [] d noEffect ▸ p.property)).elim

end Controls
end Yulang.I144.C694.Envelope
