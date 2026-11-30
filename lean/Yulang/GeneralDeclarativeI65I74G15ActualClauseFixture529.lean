import Yulang.GeneralDeclarativeI65I74G15WhereWire529
import Yulang.GeneralDeclarativeI65I74G14FixtureSource528

set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalWhere529.Fixture

open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400)
open GeneralDeclarations (Declaration Clause)
open GeneralDeclarativeEmissionForest322 (Placement)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open CommonRoleOutermostResolver (Tree)
open OriginalProjection528.Fixture (smallSource528 actualCore528)

def clRecord529 : Clause := ⟨701,7,[.record 5 (.var 8) (.var 9)],[]⟩
def clVariant529 : Clause := ⟨703,7,[.variant 6 (.var 8)],[]⟩
def clVar529 : Clause := ⟨705,7,[.var 9],[]⟩
def decl529 : Declaration :=
  ⟨860,7,[.record 5 (.var 8) (.var 9)],[clRecord529,clVariant529,clVar529],[],[]⟩

def authoredBundle529 : InputBundle :=
  ⟨⟨.absent,[]⟩,⟨.absent,[]⟩,⟨0,[⟨7,1,[]⟩]⟩,[decl529]⟩
def compiledEnvironment529 : Environment :=
  ⟨0,0,0,smallSource528,
    (GeneralDeclarativeWitnessSparseVariance357.compile smallSource528).get (by decide +kernel),
    (GeneralSourceMetadataBareBundle291.compile authoredBundle529).get (by decide +kernel)⟩
def sourceCore529 : GeneralDeclarativeI65.State :=
  {actualCore528 with current := {actualCore528.current with environment := compiledEnvironment529}}
def parentRequest529 : Request := ⟨[861,2],⟨7,[⟨10,11,12⟩],[]⟩⟩
def placed529 : Placement :=
  ⟨fun c _ => if c.id=701 then ⟨31,32,33⟩ else ⟨41,42,43⟩,fun _ _ => 90⟩
def sourceFrame529 : AuthoredBodyFrame393 sourceCore529 parentRequest529 :=
  ⟨0,decl529,rfl,by decide +kernel,placed529,fun n => if n=9 then ⟨51,52,53⟩ else ⟨61,62,63⟩⟩

def recordRow529 : ClauseWire529 := ⟨0,0,clRecord529,[861,2,0],7,[(31,32,33)],[]⟩
def variantRow529 : ClauseWire529 := ⟨0,1,clVariant529,[861,2,1],7,[(41,42,43)],[]⟩
def variableRow529 : ClauseWire529 := ⟨0,2,clVar529,[861,2,2],7,[(51,52,53)],[]⟩
def testedChildren529 : List Tree := [.selected 12 [],.pending,.ambiguous]
def expectedOrdered529 : WhereReport529 :=
  ⟨[recordRow529,variantRow529,variableRow529],.selected 860 testedChildren529⟩

theorem three_real_original_clauses_keep_lexical_intervals_and_distinct_child_occurrences529 :
    originalClauseTape529 sourceFrame529 = expectedOrdered529.clauses ∧
    (frameWhereKids400 sourceFrame529).map (fun r => r.occurrence) = [[861,2,0],[861,2,1],[861,2,2]] ∧
    checkWhereReport529 sourceFrame529 testedChildren529 expectedOrdered529 = true := by
  decide +kernel

theorem actual_emission_rejects_swapped_equal_role_clauses_wrong_position_and_an_extra_diagnostic529 :
    let check := checkWhereReport529 sourceFrame529 testedChildren529
    check {expectedOrdered529 with clauses := [variantRow529,recordRow529,variableRow529]} = false ∧
    check {expectedOrdered529 with clauses := [{recordRow529 with literal := clVariant529},variantRow529,variableRow529]} = false ∧
    check {expectedOrdered529 with clauses := [recordRow529,{variantRow529 with childOccurrence := [861,2,0]},variableRow529]} = false ∧
    check {expectedOrdered529 with tree := .selected 860 [.pending,.selected 12 [],.ambiguous]} = false ∧
    check {expectedOrdered529 with tree := .selected 860 (testedChildren529 ++ [.selected 70 []])} = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalWhere529.Fixture
