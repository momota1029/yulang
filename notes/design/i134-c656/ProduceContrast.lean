import ProducePacket

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C656ProduceContrast
open C656ProducePacket

set_option maxRecDepth 36000
set_option cbv.maxSteps 15000000
set_option maxHeartbeats 80000000
attribute [local cbv_eval] String.contains_char_eq

def parentAt (member : String) : Decl629 := .impl ⟨"P",.listVar "a",[
  ⟨"a","L",some ("a",.outVar "z")⟩,⟨"a","R",some ("b",.named "e")⟩],
  [("n",.ordinary (.outVar "z")),("w",.project "a" member)],some ("p",.ctor "e" "t")⟩

def sourceAt (member : String) : Source :=
  {src with decls := [d0,d1,d2,d3,d4,d5,parentAt member]}

def projectAt (member : String) : ProjectionAt := {pick with member}
def chosenIssuer (g : GroundRelease) (name : String) (whereOrdinal : Nat) : Bool :=
  g.projection.any fun p => p.whereRole == name && p.whereOrdinal == whereOrdinal

theorem original_uses_left : (produce (sourceAt "a") (projectAt "a")).any
    (fun g => chosenIssuer g "L" 0) = true := by cbv

theorem variant_uses_right : (produce (sourceAt "b") (projectAt "b")).any
    (fun g => chosenIssuer g "R" 1) = true := by cbv

theorem missing_member_has_no_completed_release :
    produce (sourceAt "z") (projectAt "z") = none := by cbv

theorem equal_width_does_not_identify_issuer :
    (Decl629.emit (parentAt "a")).utf8ByteSize = (Decl629.emit (parentAt "b")).utf8ByteSize ∧
    (produce (sourceAt "a") (projectAt "a")).any (fun g => chosenIssuer g "L" 0) = true ∧
    (produce (sourceAt "b") (projectAt "b")).any (fun g => chosenIssuer g "R" 1) = true := by
  exact ⟨rfl,original_uses_left,variant_uses_right⟩

#print axioms equal_width_does_not_identify_issuer
#print axioms missing_member_has_no_completed_release

end C656ProduceContrast
