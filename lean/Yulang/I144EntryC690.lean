import Yulang.I144GroundClosureC690
import Yulang.I143LiteralCallReject687

/-! Frozen outer entry for I-144. Outside the independent fragment, keep
the original source model. Inside it, only the actual old return may
be reused. No legacy rejection is authoritative: the resume step can
emit rejection only if all source results have been ruled out. -/
namespace Yulang.I144.C690.EntryPoint
open Fragment (Program test)
open Interface (Outcome Residual Scheme Valuation Typed)
open Yulang.I142.C677 (Input Declarative raw)
open Yulang.I141.C675 (Alternative)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (extend)
open Yulang.I143.C678
open Yulang.I143.C687
open Yulang.I143.C689
variable {s n : Nat}

/-- Ground schemes preserve both sets of parameters from the real
solver; they are not guessed witnesses. -/
def groundScheme (i : Input s) (a : Alternative s)
    (sound : ∀ (r : a.RParameters) (v : a.VParameters), Declarative i (a.instantiate r v)) :
    Scheme (Program.ground (n := n) i) :=
  ⟨.packed,a.RParameters × a.VParameters,fun _ p => a.instantiate p.1 p.2,fun _ p => sound p.1 p.2⟩

def original : (i : Program s n) → Residual i
  | .ground i => .ground (raw i) (Yulang.I142.C677.raw_models_exact142 i)
  | .family i => .family i

def admitted (i : Input s) : Decidable i.Admissible :=
  inferInstanceAs (Decidable (i.declarations.wellKinded = true ∧
    (i.declarations.map CommonEffectRequestGeneration.Declaration.key).Nodup))

def beginGround (i : Input s) : Outcome (Program.ground (n := n) i) :=
  letI : Decidable i.Admissible := admitted i
  if ok : i.Admissible then
    match prev : Yulang.I143.C678.resume i with
    | .inferred (a::as) =>
      .returned ((a::as).attach.map (fun entry => groundScheme i entry.val (by
        intro r v
        have m : entry.val ∈ (Yulang.I143.C678.resume i).alternatives := by
          rw [prev]
          exact entry.property
        exact resume_sound i ok entry.val m r v)))
    | .deferred f => .deferred (.ground f (fun out => resumedDeferred_exact i f prev out))
    | _ => .deferred (original (.ground i))
  else .deferred (original (.ground i))

def begin : (i : Program s n) → Outcome i
  | .ground i => beginGround i
  | .family i => .deferred (.family i)

def fromClosed (i : Input s) (f : GroundClosure.Fm s)
    (models : ∀ c : Computation, f.Holds (extend Empty.elim c) ↔ Declarative i c)
    (done : GroundClosure.Closed f) : Outcome (Program.ground (n := n) i) :=
  if empty : done.alternatives = [] then
    .rejected (fun _ out h => GroundClosure.empty f done empty out ((models out).mpr h))
  else .returned (done.alternatives.attach.map (fun a => groundScheme i a.val (fun r v =>
    (models (a.val.instantiate r v)).mp (done.sound a.val a.property r v))))

def finishGround (i : Input s) (f : GroundClosure.Fm s)
    (models : ∀ c : Computation, f.Holds (extend Empty.elim c) ↔ Declarative i c) :
    Outcome (Program.ground (n := n) i) :=
  if impossible : LiteralCallReject.check i = true then
    .rejected (fun _ out h => LiteralCallReject.check_exact_negative i impossible ⟨out,h⟩)
  else match GroundClosure.close f with
    | some done => fromClosed i f models done
    | none => .deferred (.ground f models)

def familyScheme (i : SymbolicEntry.Input n) (a : OuterSymbolic.Export n)
    (e : OuterSymbolic.infer (s := s) (.family i) = .symbolic a) :
    Scheme (Program.family (s := s) i) where
  form := .family a.template
  Params := Unit
  instantiate := fun v _ => (a.template.interpret v).numeric
  sound := by
    intro v _
    have t := (OuterSymbolic.source_scheme_exact i a e v _).mpr (Yulang.I143.C679.LetEta.comp_refl _)
    obtain ⟨_,_,_,_,_,_,_,h⟩ := t
    exact h

def finishFamily (i : SymbolicEntry.Input n) : Outcome (Program.family (s := s) i) :=
  match returned : OuterSymbolic.infer (s := s) (.family i) with
  | .symbolic a => .returned [familyScheme i a returned]
  | _ => .deferred (.family i)

def resume : {i : Program s n} → Outcome i → Outcome i
  | _, .deferred (.ground f exactModel) => finishGround _ f exactModel
  | _, .deferred (.family i) => finishFamily i
  | _, prior => prior

def run (i : Program s n) : Outcome i :=
  if test i then resume (begin i) else .deferred (original i)

def FixedExactC690 : Prop := Interface.ExactInFC690 run
def FixedPrincipalC690 : Prop := Interface.PrincipalInFC690 run
def FixedRejectC690 : Prop := Interface.RejectionSafeC690 run

end Yulang.I144.C690.EntryPoint
