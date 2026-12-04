import Yulang.GeneralDeclarativeI65I74SurfaceA2I119FixtureData622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.C623Body
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

def leftSeed : Imp := {Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.leftSeed with body := .ctor "rose" "one"}

def exFile : File :=
  [.enum "seed" "one",.enum "stone" "one",.enum "rose" "one",.enum "azure" "one",
   .role leftRole,.role rightRole,.role pairRole,.role finalRole,
   .impl leftStone,.impl leftSeed,.impl rightSeed,.impl pairImpl,.impl finalAzure,.impl finalRose,
   .call makeCall,.call finishCall]

def positiveText : String := "enum seed = one\n\nenum stone = one\n\nenum rose = one\n\nenum azure = one\n\nrole LeftLabel 'x:\n    type out\n    our x.left_label: () -> str\n\nrole RightLabel 'x:\n    type out\n    our x.right_label: () -> str\n\nrole PairLabel 'x:\n    type out\n    our x.make_ready: () -> out\n\nrole FinalLabel 'x:\n    our x.finish: () -> str\n\nimpl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"\n\nimpl LeftLabel seed:\n    type out = rose\n    our x.left_label u = rose::one\n\nimpl RightLabel seed:\n    type out = azure\n    our x.right_label u = \"right\"\n\nimpl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(out = azure)\n    type out = 'x\n    our x.make_ready u = rose::one\n\nimpl FinalLabel azure:\n    our x.finish u = \"wrong-head\"\n\nimpl FinalLabel rose:\n    our x.finish u = \"released\"\n\nmy prepared = [seed::one].make_ready ()\nmy finalized = prepared.finish ()\n"

def positiveBytes := positiveText.toUTF8
abbrev exClaim := Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.exClaim

def exReference : OriginalRelease :=
  ⟨makeCall,finishCall,"seed","one",0,pairImpl,leftSeed,rightSeed,finalRose,
   pairRole,leftRole,rightRole,finalRole,leftWhere,rightWhere,"a","out",.outVar "x",
   2,3,2,"rose","azure","rose","one","one","one","released"⟩

set_option maxRecDepth 8192 in
theorem positive_original_canonical : CanonicalSource positiveBytes exFile 15 := by
  refine ⟨?_,by decide,by decide,by decide,by decide,makeCall,finishCall,by decide,by decide⟩
  congr 1


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.C623Body
