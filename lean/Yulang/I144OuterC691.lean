import Yulang.I144BoundaryEvidenceC690

/-! The C691 interface has valuation-indexed instances. A symbolic
return is a certified model, not an unchecked ground Alternative. -/
namespace Yulang.I144.C691
open C690.Fragment (Program F test)
open C690.Interface (Admissible Typed Valuation)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp extend)
open Yulang.I142.C677 (Input Declarative raw)
open Yulang.I143.C689

structure Scheme (i : Program s n) where
  Params : Valuation i → Type
  instantiate : (v : Valuation i) → Params v → Computation
  sound : ∀ v p, Typed i v (instantiate v p)

def Scheme.Up (a : Scheme i) (v : Valuation i) (out : Computation) : Prop :=
  ∃ p : a.Params v, Comp.le Common.model (a.instantiate v p) out

def lift (a : C690.Interface.Scheme i) : Scheme i :=
  ⟨fun _ => a.Params,a.instantiate,a.sound⟩

def familyModel (i : SymbolicEntry.Input n) (p : C690.ResidualComposition.Packet i.table i.ast) :
    Scheme (Program.family (s := s) i) :=
  let a := C690.ResidualCoverage.indexed p
  ⟨a.params,a.interpret,a.valid⟩

structure Pending (i : Program s n) where
  original : C690.Interface.Residual i

inductive Outcome : Program s n → Type 1 where
  | returned {i : Program s n} (schemes : List (Scheme i)) : Outcome i
  | symbolic (i : SymbolicEntry.Input n) (packet : C690.ResidualComposition.Packet i.table i.ast) :
      Outcome (Program.family i)
  | deferred {i : Program s n} (p : Pending i) : Outcome i
  | rejected {i : Program s n} (no : ∀ v out, ¬ Typed i v out) : Outcome i

def Outcome.results : {i : Program s n} → Outcome i → List (Scheme i)
  | _, .returned xs => xs
  | _, .symbolic i p => [familyModel i p]
  | _, _ => []

def Outcome.isRejected : {i : Program s n} → Outcome i → Bool
  | _, .rejected _ => true
  | _, _ => false

def original (i : Program s n) : Outcome i :=
  .deferred ⟨C690.EntryPoint.original i⟩

def ofLegacy {i : Program s n} : C690.Interface.Outcome i → Outcome i
  | .returned xs => .returned (xs.map lift)
  | .deferred p => .deferred ⟨p⟩
  | .rejected no => .rejected no

def ground (i : Input s) : Outcome (Program.ground (n := n) i) :=
  match C690.EntryPoint.beginGround i with
  | .deferred (.ground f exactModel) => ofLegacy (C690.EntryPoint.finishGround i f exactModel)
  | old =>
    match C690.GroundClosure.close (raw i) with
    | some done => ofLegacy (C690.EntryPoint.fromClosed i _ (Yulang.I142.C677.raw_models_exact142 i) done)
    | none => ofLegacy old

/-- Start with raw source for a symbolic program. Only a successfully
compiled exact packet is promoted to a symbolic scheme. -/
def resumeFamily (i : SymbolicEntry.Input n) : Outcome (Program.family (s := s) i) :=
  match C690.ResidualComposition.compile i.table i.ast with
  | some p => .symbolic i p
  | none => original (.family i)

def run (i : Program s n) : Outcome i :=
  if test i then
    match i with
    | .ground i => ground i
    | .family i => resumeFamily i
  else original i

abbrev Entry := ∀ {s n}, (i : Program s n) → Outcome i

def ExactInFC691 (entry : Entry) : Prop :=
  ∀ s n (i : Program s n), Admissible i → F i → ∀ (v : Valuation i) out,
    Typed i v out ↔ ∃ a ∈ (entry i).results, a.Up v out

def PrincipalInFC691 (entry : Entry) : Prop :=
  ∀ s n (i : Program s n), Admissible i → F i →
    (∃ (v : Valuation i) (out : Computation), Typed i v out) →
    ∃ a ∈ (entry i).results, ∀ v out, Typed i v out ↔ a.Up v out

def RejectionSafeC691 (entry : Entry) : Prop :=
  ∀ s n (i : Program s n), Admissible i → (entry i).isRejected = true →
    ∀ v out, ¬ Typed i v out

def FixedExactC691 : Prop := ExactInFC691 run
def FixedPrincipalC691 : Prop := PrincipalInFC691 run
def FixedRejectionC691 : Prop := RejectionSafeC691 run

end Yulang.I144.C691
