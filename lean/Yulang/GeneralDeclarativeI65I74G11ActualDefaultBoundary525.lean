import Yulang.GeneralDeclarativeI65I74G11DefaultBoundary525
import Yulang.GeneralDeclarativeI65I74G11CompoundActualSource525

set_option maxHeartbeats 66000000
set_option maxRecDepth 58000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture

open WholeMerge517.Fixture
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDictionaryAssociatedProvenance (lookup)

def actualDefaultBundle525 :=
  {compoundBundle525 with roles := ⟨0,[⟨7,2,[(76,none),(77,some (.var 0)),(78,some (.var 1))]⟩,⟨8,0,[]⟩]⟩}

def defaultBoundaryEnv525 := (prepare actualDefaultBundle525).get (by decide +kernel)
def defaultBoundaryCore525 : GeneralDeclarativeI65.State :=
  {compoundCore525 with current := {compoundCore525.current with environment := defaultBoundaryEnv525}}
def withOneActualDefault525 : I72.Request :=
  {compoundRequest525 with demand :=
    {compoundRequest525.demand with outputs := [⟨77,81⟩,⟨78,83⟩]}}
def actualDefaultFrame525 (q : I72.Request)
    (visible : compoundDecl525 ∈ GeneralDeclarativeI65.visible defaultBoundaryCore525 q) :
    AuthoredBodyFrame393 defaultBoundaryCore525 q :=
  ⟨1,compoundDecl525,rfl,visible,compoundFrame525.placement,compoundFrame525.input⟩

def wholeExplicitWhileDefaultExists525 :=
  actualDefaultFrame525 compoundRequest525 (by decide +kernel)
def onlyOneOutputDefaults525 :=
  actualDefaultFrame525 withOneActualDefault525 (by decide +kernel)

theorem same_name_authored_explicit_body_beats_its_default_but_another_default_is_not_silently_dropped525 :
    lookup (authoredRegistry defaultBoundaryCore525.current).roles compoundDecl525 77 =
      some compoundSecondBody525 ∧
    lookup (authoredRegistry defaultBoundaryCore525.current).roles compoundDecl525 78 =
      some (.default 7 78 (.var 1)) ∧
    ((produceExplicitWritesFromSyntax525 wholeExplicitWhileDefaultExists525 compound_decl_is_identified525).map
      (WhereAssociated432.compareWrites432 expectedCompoundWrites525)) = some true ∧
    (produceExplicitWritesFromSyntax525 onlyOneOutputDefaults525 compound_decl_is_identified525).isSome = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525.Fixture
