import Yulang.GeneralDeclarativeI65I74G11EnrichedExplicitPostfit525
import Yulang.GeneralDeclarativeI65I74SourceSupply522

namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526

open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6MixedRhs401 NamedMixedTree401
  substituteMixedRhs401 instantiateName401)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarationPatterns (normalize)
open GeneralDictionaryAssociatedProvenance (Body Supplies)
open GeneralDeclarativeWhere319 (Capture)
open RetainedFull445 (FullProblem)
open ResidualScope508 (appendExactRows509 decodeRowWrite509)
open OriginalExplicit525 (enrichFullProblem525 PhysicalWriteMeans525)

structure AuthoredOutputSlot526 {s : GeneralDeclarativeI65.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s q) (i : Fin q.demand.outputs.length) where
  body : Body
  origin : Supplies (authoredRegistry s.current).roles f.decl q.demand.outputs[i].name body
  plan : B6MixedRhs401 s false (normalize (bodyPattern body))
  rhs : NamedMixedTree401 s (f.slots body) false (normalize (bodyPattern body))
  formed : substituteMixedRhs401 (instantiateName401 (f.slots body)) plan = some rhs

def AuthoredOutputSlot526.wire {s q f i} (a : @AuthoredOutputSlot526 s q f i) : Check408.Write :=
  ⟨q.occurrence,f.ordinal,i.val,q.demand.outputs[i],a.body,Check408.encodeRhs a.rhs⟩

def ExactAuthoredOutputTape526 {s : GeneralDeclarativeI65.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s q) (ws : List Check408.Write) : Prop :=
  ∃ slots : ∀ i : Fin q.demand.outputs.length, AuthoredOutputSlot526 f i,
     ws = List.ofFn fun i => (slots i).wire

def OriginalDefaultAddresses526 {s : GeneralDeclarativeI65.State} {q : I72.Request}
    (f : AuthoredBodyFrame393 s q) : Prop :=
  ∀ (i : Fin q.demand.outputs.length) (a : AuthoredOutputSlot526 f i) role name rhs,
    a.body = .default role name rhs →
    (∀ eq ∈ f.decl.associated, eq.name ≠ q.demand.outputs[i].name) ∧
    ∀ n ∈ (normalize (bodyPattern a.body)).variables, ∃ c : Capture,
      q.demand.arguments[n]? = some c ∧
      f.slots a.body n = some ⟨c.center,c.center,c.center⟩

/-- Fixed G12 statement for the original typed frame. The compiler
does not elect a head, invent a missing positional argument, or
assert that every possible Yulang RHS is in the existing B6 grammar. -/
def G12Goal : Prop :=
  SourceSupport502.SourceSupply522 →
  ∀ (p : FullProblem) (f : AuthoredBodyFrame393 p.old.state.core p.old.root), f.decl.Identified →
    ∃ (produce : Option (List Check408.Write)) (check : List Check408.Write → Bool)
      (atlas : GeneralDeclarativeI65.B6OccurrenceAtlas401 p.old.state.core),
      (∀ writes, produce = some writes ↔ ExactAuthoredOutputTape526 f writes) ∧
      (∀ writes, check writes = true ↔ ExactAuthoredOutputTape526 f writes) ∧
      OriginalDefaultAddresses526 f ∧
      (∀ writes, ExactAuthoredOutputTape526 f writes →
        let enriched := enrichFullProblem525 p atlas
        ∃ rows : List (RetainedEquation enriched.old.state),
          rows.map decodeRowWrite509 = writes ∧
          ∀ m : I72.Model, FitsFull (appendExactRows509 enriched rows).state m ↔
            FitsFull p.state m ∧ ∀ w ∈ writes, PhysicalWriteMeans525 m w)

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526
