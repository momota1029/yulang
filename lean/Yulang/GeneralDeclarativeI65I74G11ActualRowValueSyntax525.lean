import Yulang.GeneralDeclarativeI65I74G11ComputedCompound525
import Yulang.GeneralDeclarativeI65I74MixedFixedSource442

set_option maxHeartbeats 66000000
set_option maxRecDepth 58000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture

open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6MixedRhs401 substituteMixedRhs401 instantiateName401)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessSparseVariance357 (Source)
open GeneralDeclarativeWitnessConstructorModes357 (Environment readUse)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open GeneralDeclarations (Declaration Equation)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDictionaryAssociatedProvenance (Body)
open RefPositions441 (pattern layout)
open WhereAssociated432 (compareWrites432)

def realRefArrowSource525 : Source 1 1 1 :=
  ⟨[⟨5,[(.row,1),(.value,0)]⟩],fun _ =>
    .arrow (.inr 0) .empty (.inr 0) (.var 0),fun _ => 0⟩

def realRefRow525 : Row := ⟨5,some ⟨[.row,.type],5⟩,.unclassified⟩

def realRefRhs525 : Pattern := pattern 5 3 4
def realRefEquation525 : Equation := ⟨14,9,realRefRhs525⟩
def realRefDecl525 : Declaration :=
  ⟨7,13,[realRefRhs525],[],[realRefEquation525],[]⟩
def realRefBundle525 : InputBundle :=
  ⟨⟨.absent,[realRefRow525]⟩,⟨.absent,[realRefRow525]⟩,⟨0,[⟨13,1,[(9,none)]⟩]⟩,[realRefDecl525]⟩
def realRefGraph525 :=
  (GeneralDeclarativeWitnessSparseVariance357.compile realRefArrowSource525).get (by decide +kernel)
def realRefResolved525 :=
  (GeneralSourceMetadataBareBundle291.compile realRefBundle525).get (by decide +kernel)
def realRefEnv525 : Environment := ⟨1,1,1,realRefArrowSource525,realRefGraph525,realRefResolved525⟩
def realRefCore525 : GeneralDeclarativeI65.State :=
  ⟨⟨realRefEnv525,⟨⟨[],[]⟩,[]⟩,[]⟩,List.replicate 5 [] ++ [layout],[],[]⟩

theorem real_arrow_body_derives_actual_covariant_row_and_invariant_value525 :
    GeneralDeclarativeWitnessSparseVariance357.lookup realRefGraph525 5 = some layout ∧
    (readUse realRefEnv525 5 2).isSome = true ∧
    (readUse realRefEnv525 5 1).isSome = false := by
  decide +kernel

def realRefRequest525 : I72.Request := ⟨[919],⟨13,[⟨48,49,50⟩],[⟨9,85⟩]⟩⟩
def realRefInput525 (n : Nat) : Capture :=
  if n = 3 then ⟨11,12,13⟩ else if n = 4 then ⟨21,22,23⟩ else ⟨0,0,0⟩
def realRefFrame525 : AuthoredBodyFrame393 realRefCore525 realRefRequest525 :=
  ⟨0,realRefDecl525,rfl,by decide +kernel,compoundFrame525.placement,realRefInput525⟩
theorem real_ref_decl_identified525 : realRefDecl525.Identified :=
  GeneralDeclarativeWitnessChecks349.identified (by decide +kernel)

def expectedRowValueRhs525 : Check408.TypeWire :=
  .node 4 [5] [.node 11 [1,0,3,11,12,13] [], .node 10 [0,2,4,21,22,23] []]
def expectedRowValueWrite525 : Check408.Write :=
  ⟨[919],0,0,⟨9,85⟩,.explicit realRefEquation525,expectedRowValueRhs525⟩

theorem the_original_ref_rhs_compiles_row_then_interval_value_without_a_legacy_atlas525 :
    ((produceExplicitWritesFromSyntax525 realRefFrame525 real_ref_decl_identified525).map
      (compareWrites432 [expectedRowValueWrite525])) = some true := by
  decide +kernel

def normalizedRefRhsIn525 (context : Bool) : Option Check408.TypeWire := do
  let plan ← compilePresentB6Plan525 realRefCore525 context (normalize realRefRhs525)
  let term ← substituteMixedRhs401 (instantiateName401 (realRefFrame525.slots (.explicit realRefEquation525))) plan
  pure (Check408.encodeRhs term)

theorem inherited_invariance_changes_the_genuine_row_slot_without_reordering_or_losing_either_capture525 :
    (normalizedRefRhsIn525 false).map (ExplicitPick419.eqWire expectedRowValueRhs525) = some true ∧
    (normalizedRefRhsIn525 true).map (ExplicitPick419.eqWire
      (.node 4 [5] [.node 12 [1,0,3,11,12,13] [], .node 10 [0,2,4,21,22,23] []])) = some true := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture
