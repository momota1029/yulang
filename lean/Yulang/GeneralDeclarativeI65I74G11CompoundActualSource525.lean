import Yulang.GeneralDeclarativeI65I74G11ExplicitRows525
import Yulang.GeneralDeclarativeI65I74G08MixedFrozenPostfit521

set_option maxHeartbeats 65000000
set_option maxRecDepth 58000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture

open WholeMerge517 WholeMerge517.Fixture
open RetainedFull445 (FullProblem liftProblem)
open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6OccurrenceAtlas401 B6MixedRhs401)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare)
open GeneralDeclarativeWitnessConstructorModes357 (readUse)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDictionaryAssociatedProvenance (Body)
open GeneralDeclarations (Declaration Equation)
open GeneralDeclarationPatterns (normalize)
open RoutedNominalPoint456 (cov)
open ResidualScope508 (requestEq509 decodeRowWrite509)

def compoundSecondEquation525 : Equation :=
  ⟨207,77,.variant 111 (.record 55 (.app 20 [.var 32]) (.var 101))⟩
def compoundSecondBody525 : Body := .explicit compoundSecondEquation525

def compoundDecl525 : Declaration :=
  {frozenMixedDecl521 with associated := [literalPlainDefinition518,compoundSecondEquation525]}
def compoundBundle525 :=
  {frozenMixedBundle521 with declarations := [literalNullaryChildDecl518,compoundDecl525]}
def compoundEnv525 := (prepare compoundBundle525).get (by decide +kernel)
def compoundCore525 : GeneralDeclarativeI65.State :=
  {frozenMixedCore521 with
    current := {frozenMixedCore521.current with environment := compoundEnv525}
    modes := List.replicate 20 [] ++ [[cov]]}
def compoundRequest525 : I72.Request :=
  {frozenMixedRequest521 with demand :=
    {frozenMixedRequest521.demand with outputs := [⟨76,80⟩,⟨77,81⟩,⟨77,82⟩]}}

def compoundFrame525 : AuthoredBodyFrame393 compoundCore525 compoundRequest525 :=
  ⟨1,compoundDecl525,rfl,by decide +kernel,frozenMixedFrame521.placement,frozenMixedInput521⟩

theorem compound_decl_is_identified525 : compoundDecl525.Identified :=
  GeneralDeclarativeWitnessChecks349.identified (by decide +kernel)

def compoundNominalUse525 := (readUse compoundEnv525 20 1).get (by decide +kernel)

def compoundSecondPlan525 : B6MixedRhs401 compoundCore525 false (normalize (bodyPattern compoundSecondBody525)) :=
  .variant 111 (.record 55
    (.declaredApp 20 (params := [cov]) compoundNominalUse525 (by decide +kernel) (by decide +kernel)
      (.cons (.valuePoint 32 rfl (by decide +kernel) ()) .nil))
    (.binder 101 ()))

def compoundAtlas525 (duplicateAnnotated : Bool) : B6OccurrenceAtlas401 compoundCore525 :=
  ⟨fun q ord i body =>
    letI := requestEq509
    if q = compoundRequest525 ∧ ord = 1 then
      if first : literalPlainBody518 = body then
        if i.val = 0 then some (first ▸ (show B6MixedRhs401 _ false
          (normalize (bodyPattern literalPlainBody518)) from .binder 101 ())) else none
      else if second : compoundSecondBody525 = body then
        if i.val = 1 || (duplicateAnnotated && i.val = 2) then
          some (second ▸ compoundSecondPlan525) else none
      else none
    else none⟩

def compoundState525 (duplicateAnnotated := true) : I72.State :=
  ⟨compoundCore525,compoundAtlas525 duplicateAnnotated⟩
def compoundProblem525 (duplicateAnnotated := true) : FullProblem :=
  liftProblem ⟨compoundState525 duplicateAnnotated,compoundRequest525⟩

def realCompoundWire525 : Check408.TypeWire :=
  .node 2 [111] [.node 1 [55] [.node 4 [20] [.node 9 [0,0,32,63,70,64] []],
    .node 0 [101,30,31,32] []]]

def expectedCompoundWrites525 : List Check408.Write :=
  [literalOuterMixedWrite520,
   ⟨[710],1,1,⟨77,81⟩,compoundSecondBody525,realCompoundWire525⟩,
   ⟨[710],1,2,⟨77,82⟩,compoundSecondBody525,realCompoundWire525⟩]

def checkActualCompound525 (annotated : Bool) (reported : List Check408.Write) : Bool :=
  checkExplicitWrites525 (p := compoundProblem525 annotated) compoundFrame525 compound_decl_is_identified525 reported

theorem actual_explicit_compound_rhs_keeps_the_original_record_and_nominal_and_both_named_targets525 :
    checkActualCompound525 true expectedCompoundWrites525 = true ∧
    checkActualCompound525 false expectedCompoundWrites525 = false ∧
    checkActualCompound525 true expectedCompoundWrites525.reverse = false ∧
    checkActualCompound525 true (expectedCompoundWrites525.take 2) = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture
