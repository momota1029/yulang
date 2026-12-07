import Yulang.I144FragmentC690
import Yulang.I143Subsumption687

/-! The three named contracts are distinct. The input has no guessed
inference result. Coverage is about membership in the actual entry's
returned scheme list, not membership in an implementation recognizer. -/
namespace Yulang.I144.C690.Interface
open Yulang.I144.C690.Fragment (Program F)
open Common (Ty)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp extend)
open CommonEffectFormula (Formula)
open Yulang.I143.C689
open Yulang.I142.C677 (Input Declarative)
variable {s n : Nat}

def Valuation : Program s n → Type
  | .ground _ => Unit
  | .family _ => Fin n → Ty

def Admissible : Program s n → Prop
  | .ground i => i.Admissible
  | .family i => ∀ a ∈ i.table, ∀ b ∈ i.table,
      a.declaration = b.declaration → a.center = b.center

/-- Independent pre-existing Typing after interpreting declarations.
Neither the family matcher nor generated obligations define this. -/
def Typed : (i : Program s n) → Valuation i → Computation → Prop
  | .ground i, _, out => Declarative i out
  | .family i, v, out =>
    CommonEffectRecursiveSource.Typing (SymbolicTyping.semantics i.table v) [] i.ast.embed out

inductive Form (n : Nat) where
  | packed
  | family (template : OuterSymbolic.Signature n)

structure Scheme (i : Program s n) where
  form : Form n
  Params : Type
  instantiate : Valuation i → Params → Computation
  sound : ∀ v p, Typed i v (instantiate v p)

def Scheme.Up (a : Scheme i) (v : Valuation i) (out : Computation) : Prop :=
  ∃ p : a.Params, Comp.le Common.model (a.instantiate v p) out

inductive Residual : Program s n → Type 1 where
  | ground {i : Input s} (f : Formula s (Option Empty))
      (models : ∀ c : Computation, f.Holds (extend Empty.elim c) ↔ Declarative i c) :
      Residual (.ground i)
  | family (i : SymbolicEntry.Input n) : Residual (.family i)

def Residual.Holds : {i : Program s n} → Residual i → Valuation i → Computation → Prop
  | _, .ground f _, _, out => f.Holds (extend Empty.elim out)
  | _, .family i, v, out =>
    CommonEffectRecursiveSource.Typing (SymbolicTyping.semantics i.table v) [] i.ast.embed out

inductive Outcome (i : Program s n) where
  | returned : List (Scheme i) → Outcome i
  | rejected (cert : ∀ v out, ¬ Typed i v out)
  | deferred : Residual i → Outcome i

def Outcome.results : Outcome i → List (Scheme i)
  | .returned xs => xs
  | _ => []

def Outcome.isRejected : Outcome i → Bool
  | .rejected _ => true
  | _ => false

def Outcome.label : Outcome i → String
  | .returned _ => "returned"
  | .rejected _ => "rejected"
  | .deferred _ => "deferred"

abbrev Entry := ∀ {s n} (i : Program s n), Outcome i

def ExactInFC690 (entry : Entry) : Prop :=
  ∀ (s n : Nat) (i : Program s n), Admissible i → F i →
    ∀ (v : Valuation i) (out : Computation),
      Typed i v out ↔ ∃ a ∈ (entry i).results, a.Up v out

def PrincipalInFC690 (entry : Entry) : Prop :=
  ∀ (s n : Nat) (i : Program s n), Admissible i → F i →
    (∃ v : Valuation i, ∃ out : Computation, Typed i v out) →
    ∃ a ∈ (entry i).results, ∀ (v : Valuation i) (out : Computation),
      Typed i v out ↔ a.Up v out

def RejectionSafeC690 (entry : Entry) : Prop :=
  ∀ (s n : Nat) (i : Program s n), Admissible i → (entry i).isRejected = true →
    ∀ (v : Valuation i) (out : Computation), ¬ Typed i v out

end Yulang.I144.C690.Interface
