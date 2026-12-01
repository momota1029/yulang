import Yulang.GeneralDeclarativeWitnessClassifyVariance357

/-!
I-109: the fixed GD₁ statement only. It is neither an implementation,
a proof of the goal, nor an assumption added to the resolver.
-/
namespace Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557

open GeneralDeclarationPatterns
open GeneralDeclarations (Clause Declaration)
open GeneralDeclarativeWitnessDeclaredState357 (Current authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralSourceMetadataFiniteLookup291 (get)
open GeneralSourceMetadataBundle291 (SourceBundle)

-- Use the real resolved constructor, never an invented fallback handle.
def NamedTypeConstructor (cur : Current) (key : Nat) : Prop :=
  ∃ row ∈ cur.environment.source.declared.rows, row.key = key ∧
    ∃ c : Constructor, row.ctor = some c ∧
      (authoredRegistry cur).constructors key = some c ∧
      c.name = key ∧ ∀ kind ∈ c.parameters, kind = .type

-- Only this written grammar is delimited here. Substitution values are not
-- required to be in it. In particular this does not strengthen StableSmaller.
inductive WrittenTypePattern (cur : Current) : Pattern → Prop where
  | var (key : Nat) : WrittenTypePattern cur (.var key)
  | app {key : Nat} {args : List Pattern} (actual : NamedTypeConstructor cur key)
      (children : ∀ a ∈ args, WrittenTypePattern cur a) :
      WrittenTypePattern cur (.app key args)

def WrittenTypeArgs (cur : Current) (args : List Pattern) : Prop :=
  ∀ a ∈ args, WrittenTypePattern cur a

def NamedOutputFreeRole (cur : Current) (key : Nat) : Prop :=
  let src := cur.environment.source.roles
  ∃ row ∈ src.rows, row.role = key ∧ row.outputs = [] ∧
    get key (GeneralSourceMetadataRoles291.index src) = some row

/-- Membership and vocabulary of the actual declaration and literal where
clauses, independently of Signature, scoping, descent and Ready. -/
def NamedFiniteShellFragment (cur : Current) (d : Declaration) : Prop :=
  d ∈ (authoredRegistry cur).declarations ∧
  d.head ≠ [] ∧ NamedOutputFreeRole cur d.role ∧ WrittenTypeArgs cur d.head ∧
  d.associated = [] ∧ d.outputBinders = [] ∧
  ∀ child ∈ d.requirements,
    NamedOutputFreeRole cur child.role ∧ child.outputs = [] ∧
      WrittenTypeArgs cur child.arguments

def LiteralCaptureSupport (d : Declaration) : List Nat :=
  (variablesArgs d.head ++ d.requirements.flatMap
    (fun child => variablesArgs child.arguments)).eraseDups

def ClauseCaptureSupport (d : Declaration) (child : Clause) : List Nat :=
  (variablesArgs d.head ++ variablesArgs child.arguments).eraseDups

/-- Finite data only: no readiness, proof objects or boolean answer fields. -/
structure PositiveWire where
  declarationOrdinal : Nat
  captureSupport : List Nat
  clauseOrdinals : List Nat
  deriving Repr, DecidableEq

def OriginalPositiveWire (cur : Current) (d : Declaration) (w : PositiveWire) : Prop :=
  (authoredRegistry cur).declarations[w.declarationOrdinal]? = some d ∧
  w.captureSupport = LiteralCaptureSupport d ∧
  w.clauseOrdinals = List.range d.requirements.length

structure BadCaptureWire where
  declarationOrdinal : Nat
  clauseOrdinal : Nat
  captureTable : List (Nat × Pattern)
  deriving Repr, DecidableEq

/-- Interpret one physical finite negative witness at the written clause.
The certificate carries finite patterns, not an assumed failure proposition. -/
def OriginalBadCapture (cur : Current) (d : Declaration) (w : BadCaptureWire) : Prop :=
  (authoredRegistry cur).declarations[w.declarationOrdinal]? = some d ∧
  ∃ child : Clause, d.requirements[w.clauseOrdinal]? = some child ∧
    w.captureTable.map Prod.fst = ClauseCaptureSupport d child ∧
    let sigma : Nat → Pattern := fun key =>
      ((w.captureTable.find? fun entry => entry.1 == key).map Prod.snd).getD (.var key)
    ¬ Smaller (substArgs sigma d.head) (substArgs sigma child.arguments)

/-- Fixed in cycle 557, I-109 stage GD₁. Later executable implementations
must pass all clauses; absence of a positive certificate is not rejection.
The negative component is exact for original witnessed bad captures, not a
completeness claim for arbitrary reasons why a declaration is not Ready. -/
def GD1FixedGoal : Prop :=
  ∃ verifyPositive : SourceBundle → Declaration → PositiveWire → Bool,
  ∃ verifyBadCapture : SourceBundle → Declaration → BadCaptureWire → Bool,
    ∀ (cur : Current) d,
      (∀ w, verifyPositive cur.environment.source d w = true →
        NamedFiniteShellFragment cur d ∧ OriginalPositiveWire cur d w ∧
          DeclarationReady (authoredRegistry cur) d) ∧
      (NamedFiniteShellFragment cur d → DeclarationReady (authoredRegistry cur) d →
        ∃ w, verifyPositive cur.environment.source d w = true) ∧
      (∀ w, (verifyBadCapture cur.environment.source d w = true ↔ OriginalBadCapture cur d w) ∧
        (verifyBadCapture cur.environment.source d w = true → ¬ DeclarationReady (authoredRegistry cur) d))

end Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557
