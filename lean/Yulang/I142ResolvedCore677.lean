import Yulang.I141ResolvedCore675

/-! I-142, C677 freeze. C675 and its proof remain immutable. -/
namespace Yulang.I142.C677

open Yulang.I141.C675 (Resolved Alternative Outcome eraseZeroUniversals solveClause)
open Core.PresenceGeneration (CompTerm TyTerm)
open CommonEffectRequestGeneration (Computation Declaration Declarations RowExpr)
open CommonEffectFormula (Formula Scheme SchemeEnv)
open CommonEffectRecursiveSource (Binding)
open CommonEffectClauses (Clause)

variable {scopes : Nat}

/-- A source monomorphic computation annotation. Effect heads are resolved
identities; neither a solution nor a semantic predicate is supplied. -/
structure External where
  value : TyTerm Empty
  immediate : List Nat

structure Input (scopes : Nat) where
  declarations : Declarations Empty
  context : List External
  body : Resolved scopes

/-- A resolved position names a declaration; distinct positions must have
distinct operation heads. Additive extra effect heads are not declarations. -/
def Input.Admissible (input : Input scopes) : Prop :=
  input.declarations.wellKinded = true ∧ (input.declarations.map Declaration.key).Nodup

def declaredSignatures (input : Input scopes) :=
  CommonEffectDeclarationInterpretation.interpretAll Empty.elim input.declarations

def External.eval (count : Nat) (entry : External) : Computation :=
  (entry.value.eval Common.model Empty.elim,
    RowInference.keysRow (CommonSignedRows.commonAlgebra count) entry.immediate)

def declaredContext (input : Input scopes) : List (Binding scopes) :=
  input.context.map fun entry => .mono (entry.eval scopes)

/-- Independent constructor rules: lookup for request §10.3.1/§10.5.2,
handler permission §10.11, and protect/release §5.4–5.5/§10.3.2–4.
The recursive judgment sees the actual boundary and permission inputs. -/
def Declarative (input : Input scopes) (result : Computation) : Prop :=
  CommonEffectRecursiveSource.Typing (declaredSignatures input)
    (declaredContext input) input.body.embed result

/-- Finite constraint representation of the external annotation, not the
declarative judgment. The name 'none' is the current use's output. -/
def External.scheme (entry : External) : Scheme scopes (Option Empty) :=
  .and (Formula.tyLe (entry.value.rename (fun e => Empty.elim e)) (.var none))
    (.rowLe (RowExpr.heads entry.immediate) (.var none))

def syntaxContext (input : Input scopes) : SchemeEnv scopes (Option Empty) :=
  input.context.map External.scheme

def raw (input : Input scopes) : Formula scopes (Option Empty) :=
  CommonEffectRecursiveGeneration.generate
    (CommonEffectDeclarationInterpretation.renameAll some input.declarations)
    (syntaxContext input) input.body.embed (CompTerm.var none)

/-- Frozen executable entry; both rejection and deferral are distinct from
an actual alternative. The operation-table check is before generation. -/
def infer (input : Input scopes) : Outcome scopes :=
  if (input.declarations.map Declaration.key).Nodup then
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
  else .malformedDeclarations

/-- The I-142 freeze. No solver answer, success of preprocessing, finitely
supported row, or selected implementation is assumed. -/
def ResolvedRecursiveCoreSoundnessI142C677 : Prop :=
  ∀ (count : Nat) (input : Input count), input.Admissible →
    ∀ (alternative : Alternative count), alternative ∈ (infer input).alternatives →
      ∀ (rows : alternative.RParameters) (values : alternative.VParameters),
        Declarative input (alternative.instantiate rows values)

end Yulang.I142.C677
