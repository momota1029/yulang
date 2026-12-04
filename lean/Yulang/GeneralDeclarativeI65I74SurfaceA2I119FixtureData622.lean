import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Goal622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

def leftRole : Role := ⟨"LeftLabel",some "out","left_label","str"⟩
def rightRole : Role := ⟨"RightLabel",some "out","right_label","str"⟩
def pairRole : Role := ⟨"PairLabel",some "out","make_ready","out"⟩
def finalRole : Role := ⟨"FinalLabel",none,"finish","str"⟩
def leftWhere : Clause := ⟨"a","LeftLabel","out",.outVar "x"⟩
def rightWhere : Clause := ⟨"a","RightLabel","out",.named "azure"⟩
def leftStone : Imp := ⟨"LeftLabel",.named "stone",[],some ("out",.named "azure"),"left_label",.string "stone"⟩
def leftSeed : Imp := ⟨"LeftLabel",.named "seed",[],some ("out",.named "rose"),"left_label",.string "左"⟩
def rightSeed : Imp := ⟨"RightLabel",.named "seed",[],some ("out",.named "azure"),"right_label",.string "right"⟩
def pairImpl : Imp := ⟨"PairLabel",.listVar "a",[leftWhere,rightWhere],some ("out",.outVar "x"),"make_ready",.ctor "rose" "one"⟩
def finalAzure : Imp := ⟨"FinalLabel",.named "azure",[],none,"finish",.string "wrong-head"⟩
def finalRose : Imp := ⟨"FinalLabel",.named "rose",[],none,"finish",.string "released"⟩
def makeCall : Call := ⟨"prepared",.singleton "seed" "one","make_ready"⟩
def finishCall : Call := ⟨"finalized",.bound "prepared","finish"⟩

def exFile : File :=
  [.enum "seed" "one",.enum "stone" "one",.enum "rose" "one",.enum "azure" "one",
   .role leftRole,.role rightRole,.role pairRole,.role finalRole,
   .impl leftStone,.impl leftSeed,.impl rightSeed,.impl pairImpl,.impl finalAzure,.impl finalRose,
   .call makeCall,.call finishCall]

def positiveText : String := "enum seed = one\n\nenum stone = one\n\nenum rose = one\n\nenum azure = one\n\nrole LeftLabel 'x:\n    type out\n    our x.left_label: () -> str\n\nrole RightLabel 'x:\n    type out\n    our x.right_label: () -> str\n\nrole PairLabel 'x:\n    type out\n    our x.make_ready: () -> out\n\nrole FinalLabel 'x:\n    our x.finish: () -> str\n\nimpl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"\n\nimpl LeftLabel seed:\n    type out = rose\n    our x.left_label u = \"左\"\n\nimpl RightLabel seed:\n    type out = azure\n    our x.right_label u = \"right\"\n\nimpl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(out = azure)\n    type out = 'x\n    our x.make_ready u = rose::one\n\nimpl FinalLabel azure:\n    our x.finish u = \"wrong-head\"\n\nimpl FinalLabel rose:\n    our x.finish u = \"released\"\n\nmy prepared = [seed::one].make_ready ()\nmy finalized = prepared.finish ()\n"

def positiveBytes := positiveText.toUTF8
def exClaim : Claim := ⟨14,15,11,9,10,13⟩

def exReference : OriginalRelease :=
  ⟨makeCall,finishCall,"seed","one",0,pairImpl,leftSeed,rightSeed,finalRose,
   pairRole,leftRole,rightRole,finalRole,leftWhere,rightWhere,"a","out",.outVar "x",
   2,3,2,"rose","azure","rose","one","one","one","released"⟩

set_option maxRecDepth 8192 in
theorem positive_original_canonical : CanonicalSource positiveBytes exFile 15 := by
  refine ⟨?_,by decide,by decide,by decide,by decide,makeCall,finishCall,by decide,by decide⟩
  congr 1

def exWire : Wire :=
  let il := I118.address 16 11 .first
  let ir := I118.address 16 11 .second
  let io := I118.address 16 11 .parent
  let g : Issuer := ⟨14,11⟩
  ⟨[⟨11,rowOffset exFile 11,true⟩],
   [⟨8,rowOffset exFile 8,false⟩,⟨9,rowOffset exFile 9,true⟩],
   [⟨10,rowOffset exFile 10,true⟩],
   [⟨12,rowOffset exFile 12,false⟩,⟨13,rowOffset exFile 13,true⟩],
   [⟨il,whereSite exFile 11 pairImpl false leftWhere,2⟩,
    ⟨ir,whereSite exFile 11 pairImpl true rightWhere,3⟩,
    ⟨io,outputSite exFile 11 pairImpl "out" (.outVar "x"),2⟩],
   g,true,⟨g,io,useSite exFile 15 finishCall "prepared",1⟩,none,2,
   ⟨io,SurfaceA1Goal570.receiverType 15,.equal⟩,
   [(SurfaceA1Goal570.receiverType 14,.singletonList 0),
    (SurfaceA1Goal570.itemType 14,.nominal 0),(SurfaceA1Goal570.receiverType 15,.nominal 2)],
   [(SurfaceA1Goal570.receiverType 14,SurfaceA1Goal570.itemType 14)],[]⟩


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
