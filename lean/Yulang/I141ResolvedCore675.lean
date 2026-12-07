import Yulang.CommonEffectPreparedGeneration
import Yulang.CommonEffectPackedClauses
import Yulang.CommonRowHeadSolver
import Yulang.CoreExpr

/-!
# I-141 / C675: frozen interface for resolved recursive core inference

A variable slot, label, operation table position and operation key are resolved
identities. These are not inferred types, selected implementations or constraints.
Input contracts are finite source type terms, not semantic functions.

The declared rules are the independent recursive constructor judgment already
present in CommonEffectRecursiveSource. The executable side runs the actual
finite signed-row/value solver on every normalized clause. A retained formula is
not a solution, and a normalized empty result is distinct from a retained formula.
-/
namespace Yulang.I141.C675

open Core.PresenceGeneration (CompTerm)
open CommonEffectRequestGeneration (Computation Declaration Declarations Permission)
open CommonEffectFormula (Formula Scheme SchemeEnv)
open CommonEffectRecursiveSource (Boundary Binding)
open CommonEffectClauses (Clause)

variable {scopes : Nat}

/-- The constructors specified by I-141, with resolved references. The mask on
a boundary or catch is the explicit boundary contract, not a solver decision. -/
inductive Resolved (scopes : Nat) where
  | var : Nat → Resolved scopes
  | lit : Inference.Base → Resolved scopes
  | lam : Resolved scopes → Resolved scopes
  | app : Resolved scopes → Resolved scopes → Resolved scopes
  | letE : Resolved scopes → Resolved scopes → Resolved scopes
  | branch : Resolved scopes → Resolved scopes → Resolved scopes → Resolved scopes
  | pair : Resolved scopes → Resolved scopes → Resolved scopes
  | fst : Resolved scopes → Resolved scopes
  | snd : Resolved scopes → Resolved scopes
  | emptyRecord : Resolved scopes
  | record : Nat → Resolved scopes → Resolved scopes → Resolved scopes
  | field : Nat → Resolved scopes → Resolved scopes
  | variant : Nat → Resolved scopes → Resolved scopes
  | request : Nat → Resolved scopes → Resolved scopes
  | boundary : Boundary scopes → Resolved scopes → Resolved scopes
  | handler : Permission → Nat → Resolved scopes → Resolved scopes → Resolved scopes → Resolved scopes

/-- Only a constructor embedding, with no lookup of types or interpretation
choices. Protected and released rows are the existing Common operations. -/
def Resolved.embed : Resolved scopes → CommonEffectRecursiveSource.Expr scopes
  | .var index => .var index
  | .lit base => .lit base
  | .lam body => .lam body.embed
  | .app function argument => .app function.embed argument.embed
  | .letE value body => .letE value.embed body.embed
  | .branch condition yes no => .branch condition.embed yes.embed no.embed
  | .pair first second => .pair first.embed second.embed
  | .fst body => .fst body.embed
  | .snd body => .snd body.embed
  | .emptyRecord => .emptyRecord
  | .record label entry tail => .record label entry.embed tail.embed
  | .field label receiver => .field label receiver.embed
  | .variant label payload => .variant label payload.embed
  | .request operation payload => .request operation payload.embed
  | .boundary contract body => .boundary contract body.embed
  | .handler permission operation action returned operated =>
      .handler permission operation action.embed returned.embed operated.embed

/-- Same term constructors as Core.Expr. The existing shared Core node
has no handler permission field; its independent effect contract supplies
permission separately. This view therefore forgets only that local annotation;
the inference / typing paths above and below retain it. -/
def coreSignature (scopes : Nat) : Core.Signature :=
  ⟨Nat, Nat, Fin scopes, Empty, Empty⟩

def Resolved.coreView : Resolved scopes → Core.Expr (coreSignature scopes)
  | .var index => .var index
  | .lit base => .lit base
  | .lam body => .lam body.coreView
  | .app function argument => .app function.coreView argument.coreView
  | .letE value body => .letE none value.coreView body.coreView
  | .branch condition yes no => .branch condition.coreView yes.coreView no.coreView
  | .pair first second => .pair first.coreView second.coreView
  | .fst body => .fst body.coreView
  | .snd body => .snd body.coreView
  | .emptyRecord => .emptyRecord
  | .record label entry tail => .record label entry.coreView tail.coreView
  | .field label receiver => .field label receiver.coreView
  | .variant label payload => .variant label payload.coreView
  | .request operation payload => .request operation payload.coreView
  | .boundary (.protect scope permission) body =>
      .boundary (.protect scope permission.allows) body.coreView
  | .boundary (.release scope permission) body =>
      .boundary (.release scope permission.allows) body.coreView
  | .handler _ operation action returned operated =>
      .handler operation action.coreView returned.coreView operated.coreView

structure Input (scopes : Nat) where
  declarations : Declarations Empty
  context : List (CompTerm Empty)
  body : Resolved scopes

private def closed : Empty → Computation := Empty.elim

/-- The independent semantic environment is interpreted from closed source
syntax. Only inner, value-restricted let introduces inferred polymorphism. -/
def declaredSignatures (input : Input scopes) :=
  CommonEffectDeclarationInterpretation.interpretAll closed input.declarations

def declaredContext (input : Input scopes) : List (Binding scopes) :=
  input.context.map (fun term => .mono (term.eval Common.model closed))

/-- Spec 10.2, 10.5.1-2, 10.11 and 5.1-5.5. The right side is the
constructor judgment, not a formula, worklist, solver, or certificate. -/
def Declarative (input : Input scopes) (result : Computation) : Prop :=
  CommonEffectRecursiveSource.Typing (declaredSignatures input)
    (declaredContext input) input.body.embed result

def syntaxContext (input : Input scopes) : SchemeEnv scopes (Option Empty) :=
  input.context.map (fun term => Scheme.mono (term.rename some))

def raw (input : Input scopes) : Formula scopes (Option Empty) :=
  CommonEffectRecursiveGeneration.generate
    (CommonEffectDeclarationInterpretation.renameAll some input.declarations)
    (syntaxContext input) input.body.embed (CompTerm.var none)

/-- There is exactly one assignment of zero operation-local type variables.
The equality lemma for this prepass is a separate proof obligation. -/
def eraseZeroUniversals : Formula scopes α → Formula scopes α
  | .core body => .core body
  | .rowLe first last => .rowLe first last
  | .and first last => .and (eraseZeroUniversals first) (eraseZeroUniversals last)
  | .or first last => .or (eraseZeroUniversals first) (eraseZeroUniversals last)
  | .existsSlot body => .existsSlot (eraseZeroUniversals body)
  | .existsTypes count body => .existsTypes count (eraseZeroUniversals body)
  | .forallTypes 0 body =>
      (eraseZeroUniversals body).rename (Sum.elim id Fin.elim0)
  | .forallTypes (count+1) body => .forallTypes (count+1) (eraseZeroUniversals body)

abbrev PackedScheme (clause : Clause scopes (Option Empty)) :=
  CommonSignedValueUnionSolver.Scheme
    (CommonPresenceConstraintGraph.splitAtoms
      (CommonEffectPackedClauses.typeAtoms (CommonEffectPackedClauses.pack clause))).pool

/-- A compiled alternative retains its own slot map and simultaneously solved
row and value scheme. It is never a caller-supplied implication. -/
structure Alternative (scopes : Nat) where
  clause : Clause scopes (Option Empty)
  scheme : PackedScheme clause

abbrev Alternative.RParameters (c : Alternative scopes) := c.scheme.RowParameters
abbrev Alternative.VParameters (c : Alternative scopes) := c.scheme.ValueParameters

def Alternative.instantiate (c : Alternative scopes) (rows : c.RParameters) (values : c.VParameters) :
    Computation :=
  (CommonPresenceConstraintGraph.compile
    (CommonEffectPackedClauses.typeAtoms (CommonEffectPackedClauses.pack c.clause))).readback
      (c.scheme.instantiateRows rows) (c.scheme.instantiateValues rows values)
      (Fin.last c.clause.locals)

/-- The joined judgment reports its value, effect and actual residual. On the
fully solved path there is no residual. The deferred path keeps syntax and
does not assert a result type. -/
inductive Outcome (scopes : Nat) where
  | malformedDeclarations
  | rejected
  | deferred : Formula scopes (Option Empty) → Outcome scopes
  | inferred : List (Alternative scopes) → Outcome scopes

def Outcome.alternatives : Outcome scopes → List (Alternative scopes)
  | .inferred all => all
  | _ => []

def Outcome.residual : Outcome scopes → Option (Formula scopes (Option Empty))
  | .deferred formula => some formula
  | _ => none

/-- A necessary flat projection, never a substitution for the signed
constraints. A transformed lower term or disjunctive upper bound contributes
nothing to this early-rejection check. -/
def appendFlat (left right : CommonRowHeadFlow.Problem n) : CommonRowHeadFlow.Problem n :=
  ⟨left.flow ++ right.flow, left.heads ++ right.heads⟩

def flatLower (upper : Option (Fin n)) :
    CommonEffectRequestGeneration.RowExpr scopes (Fin n) → CommonRowHeadFlow.Problem n
  | .var source =>
      match upper with
      | some target => ⟨[.flow source target], []⟩
      | none => ⟨[.pure source], []⟩
  | .head key =>
      match upper with
      | some target => ⟨[], [(target, CommonSignedExpressionGraph.rawHead scopes key)]⟩
      | none => ⟨[], []⟩
  | .union first last => appendFlat (flatLower upper first) (flatLower upper last)
  | _ => ⟨[], []⟩

def flatAtom :
    CommonEffectClauses.Atom scopes (Fin n) → CommonRowHeadFlow.Problem n
  | .rowLe first (.var target) => flatLower (some target) first
  | .rowLe first .empty => flatLower none first
  | _ => ⟨[], []⟩

def flatProblem (atoms : List (CommonEffectClauses.Atom scopes (Fin n))) :
    CommonRowHeadFlow.Problem n :=
  atoms.foldr (fun atom rest => appendFlat (flatAtom atom) rest) ⟨[], []⟩

def solveClause (clause : Clause scopes (Option Empty)) : List (Alternative scopes) :=
  let atoms := CommonEffectPackedClauses.pack clause
  if (CommonRowHeadSolver.solve (flatProblem atoms)).isEmpty then []
  else (CommonEffectPackedClauses.solve atoms).map (fun scheme => ⟨clause, scheme⟩)

/-- Fast ordinary path; the existing finite exact preprocessing is used only
for remaining binders/row shapes. No residual is silently accepted. -/
def infer (input : Input scopes) : Outcome scopes :=
  if input.declarations.wellKinded then
    let formula := eraseZeroUniversals (raw input)
    let finish := fun clauses : List (Clause scopes (Option Empty)) =>
      match clauses.flatMap solveClause with
      | [] => Outcome.rejected
      | first :: rest => Outcome.inferred (first :: rest)
    match CommonEffectClauseNormalisation.normalise formula with
    | some clauses => finish clauses
    | none =>
      let residual := CommonEffectPreparedGeneration.prepare formula
      match CommonEffectClauseNormalisation.normalise residual with
      | some clauses => finish clauses
      | none => .deferred residual
  else .malformedDeclarations

/-- Frozen I-141 C675 contract. There is no success hypothesis about an
external solver and there are no restrictions on the scheme parameters.
Only the actual alternatives returned by infer are quantified here.
Completeness and most-generality are not part of this Prop. -/
def ResolvedRecursiveCoreSoundnessI141C675 : Prop :=
  ∀ (count : Nat) (input : Input count)
    (alternative : Alternative count), alternative ∈ (infer input).alternatives →
    ∀ (rows : alternative.RParameters) (values : alternative.VParameters),
      Declarative input (alternative.instantiate rows values)

end Yulang.I141.C675
