import Yulang.GeneralDeclarativeI65I74G08OrderedLocalInventory517
import Yulang.GeneralDeclarativeI65I74G08WholeReportFixture517

set_option maxHeartbeats 23000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
open GeneralDeclarativeI65 (Origin)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessCoverageFixture357 (catalog prepare)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open PlainMerged416 (variantRow416 originX6)

def secondWholeTree517 : PlainTagTree517 := .merge (.binder 201) (.binder 202)
def twoSiteDeclaration517 : Declaration :=
  ⟨84,7,[authoredPlainTagTree517 fixtureTag517 threeBinderTree517,
    authoredPlainTagTree517 fixtureTag517 secondWholeTree517],[],[],[]⟩
def twoSiteBundle517 : InputBundle :=
  ⟨⟨.absent,catalog⟩,⟨.absent,catalog⟩,⟨0,[⟨7,2,[]⟩]⟩,[twoSiteDeclaration517]⟩
def twoSiteEnv517 := (prepare twoSiteBundle517).get (by decide +kernel)
def twoSiteOrigin517 : Origin := ⟨51,[703],originX6 fixtureTag517 61⟩
def twoSiteRows517 : List Equation :=
  wholeFixtureRows517 ++ [variantRow416 50 fixtureTag517 60,
    variantRow416 51 fixtureTag517 61,variantRow416 52 fixtureTag517 62,
    ⟨61,.join (.variable 70) (.variable 71)⟩]
def twoSiteState517 : I72.State :=
  ⟨⟨⟨twoSiteEnv517,⟨⟨[],[]⟩,twoSiteRows517⟩,[]⟩,[],
    [mergeFixtureOrigin517,twoSiteOrigin517],[]⟩,⟨fun _ _ _ _ => none⟩⟩
def twoSiteRequest517 : I72.Request :=
  ⟨[704],⟨7,[⟨10,11,12⟩,⟨50,51,52⟩],[]⟩⟩
def secondWholeReport517 : LocalPlainWholeReport517 :=
  ⟨fixtureTag517,1,0,[703],[(201,(60,61,62)),(202,(60,61,62))]⟩
def secondWholeWitness517 : LocalPlainWholeWitness517 := ⟨1,4,5,6,7⟩

theorem two_actual_arguments_have_an_ordered_supported_inventory_without_swapping_rows_or_candidates517 :
    checkSupportedPlainInventory517 twoSiteState517 twoSiteRequest517 twoSiteRows517 0
      [actualLocalWholeReport517,secondWholeReport517] [localWholePhysicalWitness517,secondWholeWitness517] = true ∧
    checkSupportedPlainInventory517 twoSiteState517 twoSiteRequest517 twoSiteRows517 0
      [actualLocalWholeReport517,secondWholeReport517] [secondWholeWitness517,localWholePhysicalWitness517] = false ∧
    checkSupportedPlainInventory517 twoSiteState517 twoSiteRequest517 twoSiteRows517 1
      [actualLocalWholeReport517,secondWholeReport517] [localWholePhysicalWitness517,secondWholeWitness517] = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
