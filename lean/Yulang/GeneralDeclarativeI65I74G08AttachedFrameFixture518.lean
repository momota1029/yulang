import Yulang.GeneralDeclarativeI65I74G08WholePlainFrameHead518
import Yulang.GeneralDeclarativeI65I74G08OrderedInventoryFixture517

set_option maxHeartbeats 28000000
set_option maxRecDepth 35000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWhere319 (Capture)

def twoIndependentBodyCaptures518 (n : Nat) : Capture :=
  if n = 101 ∨ n = 102 ∨ n = 103 then ⟨30,31,32⟩
  else if n = 201 ∨ n = 202 then ⟨60,61,62⟩
  else ⟨0,0,0⟩

def twoSiteOriginalBody518 : AuthoredBodyFrame393 twoSiteState517.core twoSiteRequest517 :=
  ⟨0,twoSiteDeclaration517,rfl,by decide +kernel,
    ⟨fun _ _ => ⟨0,0,0⟩,fun _ _ => 0⟩,twoIndependentBodyCaptures518⟩

def wrongLowerCapture518 : AuthoredBodyFrame393 twoSiteState517.core twoSiteRequest517 :=
  {twoSiteOriginalBody518 with input := fun n =>
    if n = 102 then ⟨39,31,32⟩ else twoIndependentBodyCaptures518 n}

def twoSitePackets518 : List PlainArgumentPacket518 :=
  [(actualLocalWholeReport517,localWholePhysicalWitness517),(secondWholeReport517,secondWholeWitness517)]

theorem two_original_arguments_attach_to_the_same_exact_authored_body_without_any_capture_rewrite518 :
    (readPlainWholeHead518 (s:=twoSiteState517) twoSiteOriginalBody518 twoSiteRows517 twoSitePackets518).isSome = true ∧
    (readPlainWholeHead518 (s:=twoSiteState517) wrongLowerCapture518 twoSiteRows517 twoSitePackets518).isSome = false ∧
    (readPlainWholeHead518 (s:=twoSiteState517) twoSiteOriginalBody518 twoSiteRows517 (twoSitePackets518.take 1)).isSome = false ∧
    (readPlainWholeHead518 (s:=twoSiteState517) twoSiteOriginalBody518 twoSiteRows517 twoSitePackets518.reverse).isSome = false := by
  decide +kernel

theorem the_same_raw_merge_cannot_attach_without_its_exact_visible_whole_join518 :
    (attachPlainLocalAtFrame518 (s:=twoSiteState517) twoSiteOriginalBody518 (twoSiteRows517.take 3)
      actualLocalWholeReport517 localWholePhysicalWitness517).isSome = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
