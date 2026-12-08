import Yulang.I144ProjectedBoundaryC694

namespace Yulang.I144.C694.Projected
open C693.GenericFamily
open Core.PresenceGeneration (TyTerm)
open Yulang.I141.C675 (Resolved)

def quotedExtremum {r : Decl 0} {t : TyTerm (Empty ⊕ Fin r.locals)}
    (view : Readout r t s e) (j : Fin r.locals) : Closed :=
  if flags view j then .top else .bottom

theorem quoted_exact {r : Decl 0} {t : TyTerm (Empty ⊕ Fin r.locals)}
    (view : Readout r t s e) :
    (fun j => eval (quotedExtremum view j)) = extreme (flags view) := by
  funext j
  unfold quotedExtremum extreme
  split <;> rfl

def reify {table : List (Decl 0)} (r : Decl 0) (arm : Resolved s) :
    Option (ReifiedArm table r arm) :=
  match h : r.arg with
  | .authored t => do
    let view ← searchView r t arm
    if ok : checked view = true then
      some ⟨quotedExtremum view,fromReadout view h ok,quoted_exact view⟩
    else none
  | _ => none

end Yulang.I144.C694.Projected

namespace Yulang.I144.C694.ArmProbe
open Envelope (UniversalWitness)
open C693.GenericFamily (Decl semantics)
open C693.GroundSchema (schema declaration)
open CommonEffectRequestGeneration (Declaration Declarations)
open CommonEffectRecursiveSource (Typing)
open Yulang.I141.C675 (Resolved)

inductive Route where
  | representative
  | envelope
  deriving DecidableEq

def localPolicy {table : List (Decl 0)} (r : Decl 0) (arm : Resolved s) :
    Option (ReifiedArm table r arm) :=
  (Mixed.reifyMixed r arm).orElse fun _ => Projected.reify r arm

def promoteRepresentative {ds : Declarations Empty} {env : List Output} {d : Declaration Empty}
    {act : Output} {arm : Resolved s} (rep : ReifiedArm (schema ds) (declaration d) arm) :
    SourceCert (schema ds) (armEnv env act d rep.values) arm →
      UniversalWitness ds env d act arm
  | ⟨out,typed⟩ => ⟨out,fun l =>
    rep.lift (bindings env) act.model l out.model
      (arm_env_exact env act d rep.values ▸ typed)⟩

def tryRepresentative (ds : Declarations Empty) (env : List Output) (d : Declaration Empty)
    (act : Output) (arm : Resolved s) (pool : List Closed) (cut credit : Nat) :
    Nat × Option (UniversalWitness ds env d act arm) :=
  match localPolicy (table := schema ds) (declaration d) arm with
  | none => (credit,none)
  | some rep =>
    let read := (Policy.verifyWith ds localPolicy cut pool (armEnv env act d rep.values) arm).first credit
    (read.1,read.2.map (promoteRepresentative rep))

theorem representative_credit (ds : Declarations Empty) (env : List Output) (d : Declaration Empty)
    (act : Output) (arm : Resolved s) (pool : List Closed) (cut credit : Nat) :
    (tryRepresentative ds env d act arm pool cut credit).1 ≤ credit := by
  unfold tryRepresentative
  split
  · exact Nat.le_refl _
  · exact Search.first_decreases _ _

def synthesize (ds : Declarations Empty) (env : List Output) (d : Declaration Empty)
    (act : Output) (arm : Resolved s) (pool : List Closed) (cut credit : Nat) :
    Nat × Option (Route × UniversalWitness ds env d act arm) :=
  let first := tryRepresentative ds env d act arm pool cut credit
  match first.2 with
  | some p => (first.1,some (.representative,p))
  | none =>
    let next := Envelope.universalProbe ds env d act arm pool cut first.1 localPolicy
    (next.1,next.2.map fun p => (.envelope,p))

theorem total_credit (ds : Declarations Empty) (env : List Output) (d : Declaration Empty)
    (act : Output) (arm : Resolved s) (pool : List Closed) (cut credit : Nat) :
    (synthesize ds env d act arm pool cut credit).1 ≤ credit := by
  dsimp only [synthesize]
  split
  · exact representative_credit ds env d act arm pool cut credit
  · exact Nat.le_trans (Envelope.credit_respected ds env d act arm pool cut _ localPolicy)
      (representative_credit ds env d act arm pool cut credit)

namespace Controls
open Envelope.Controls (noEffect echoArm)
open RepresentativeObstruction (authored body)
open Yulang.I143.C687

def invariant :=
  synthesize [authored] [] authored noEffect body templates 2 0

def projection :=
  synthesize [authored] [] authored noEffect Projected.Controls.first templates 2 0

def relay :=
  synthesize [EchoApply.declaration] [] EchoApply.declaration noEffect echoArm templates 2 0

end Controls
end Yulang.I144.C694.ArmProbe
