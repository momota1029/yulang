import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Defaults629
import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Projection629

set_option maxRecDepth 18000
set_option maxHeartbeats 22000000
set_option linter.unusedSimpArgs false
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.Fixtures

def leftRole : Role629 :=
  ⟨"LeftLabel",[("out",some "rose")],"left_label","str",some ("left_label",.string "既定左")⟩
def rightRole : Role629 :=
  ⟨"RightLabel",[("note",some "azure")],"right_label","str",some ("right_label",.string "既定右")⟩
def pairRole (k : Bool) : Role629 :=
  ⟨"PairLabel",if k then [("out",none),("witness",none)] else [("out",none)],
    "make_ready","out",none⟩
def endRole (k : Bool) : Role629 :=
 if k then ⟨"Keep",[],"keep","str",none⟩ else ⟨"Label",[("out",none)],"label","str",none⟩

def leftScope : Scope := ⟨"a","LeftLabel",some ("out",.outVar "x")⟩
def rightScope : Scope := ⟨"a","RightLabel",some ("note",.named "azure")⟩
def labelScope : Scope := ⟨"a","LeftLabel",none⟩
def stone : Impl629 :=
  ⟨"LeftLabel",.named "stone",[],[("out",.ordinary (.named "azure"))],
    some ("left_label",.string "stone")⟩
def leftImpl (k : Bool) : Impl629 :=
  ⟨"LeftLabel",.named "seed",[],if k then [("out",.ordinary (.named "rose"))] else [],
    if k then some ("left_label",.string "明示左") else none⟩
def rightImpl (k : Bool) : Impl629 :=
  ⟨"RightLabel",.named "seed",[],if k then [] else [("note",.ordinary (.named "azure"))],
    if k then none else some ("right_label",.string "明示右")⟩
def pairImpl (k : Bool) : Impl629 :=
  ⟨"PairLabel",.listVar "a",[leftScope,rightScope],
    if k then [("out",.ordinary (.outVar "x")),("witness",.project "a" "out")]
    else [("out",.ordinary (.outVar "x"))],some ("make_ready",.ctor "rose" "one")⟩
def endImpl (k : Bool) : Impl629 :=
  if k then ⟨"Keep",.listVar "a",[],[],some ("keep",.string "保つ")⟩
  else ⟨"Label",.listVar "a",[labelScope],[("out",.project "a" "out")],
    some ("label",.string "包む")⟩

def file (k : Bool) : Source :=
  ⟨[.enum "seed" "one",.enum "stone" "one",.enum "rose" "one",.enum "azure" "one",
    .role leftRole,.role rightRole,.role (pairRole k),.impl stone,.impl (leftImpl k),
    .impl (rightImpl k),.impl (pairImpl k),.role (endRole k),.impl (endImpl k)],
    ⟨"loop","n","rose","next","loop","n"⟩,⟨"prepared",.singleton "seed" "one","make_ready"⟩,
    ⟨"finalized","loop","prepared",if k then "keep" else "label"⟩⟩

def proj (k : Bool) : ProjectionAt :=
  if k then ⟨10,1,"witness","a","out"⟩ else ⟨12,0,"out","a","out"⟩

def res (k : Bool) : Reservation :=
  let d := if k then pairImpl k else endImpl k
  let w := if k then leftScope else labelScope
  let i := (proj k).owner
  let s := if k then 138 else 140
  ⟨proj k,rhsSite (file k) i d (proj k).outputOrdinal (proj k).output (.project "a" "out"),
   4,0,scopeSite (file k) i d 0 w,"LeftLabel",s,s+16,⟨"a","LeftLabel",0,"out",s⟩⟩

def leftType (k : Bool) : I122.TypeEvidence :=
  ⟨"rose","one",2,if k then ⟨8,rhsSite (file k) 8 (leftImpl k) 0 "out" (.ordinary (.named "rose")),false⟩
    else ⟨4,partSite (rowAt (file k) 4) [leftRole.header] (I122.assocPrefix "out") "rose",true⟩⟩
def rightType (k : Bool) : I122.TypeEvidence :=
  ⟨"azure","one",3,if k then
    ⟨5,partSite (rowAt (file k) 5) [rightRole.header] (I122.assocPrefix "note") "azure",true⟩
    else ⟨9,rhsSite (file k) 9 (rightImpl k) 0 "note" (.ordinary (.named "azure")),false⟩⟩
def leftText (k : Bool) : I122.BodyEvidence :=
  if k then ⟨"明示左",⟨8,implBodySite (file k) 8 (leftImpl k) "left_label" (.string "明示左"),false⟩⟩
  else ⟨"既定左",⟨4,roleBodySite (file k) 4 leftRole "left_label" (.string "既定左"),true⟩⟩
def rightText (k : Bool) : I122.BodyEvidence :=
  if k then ⟨"既定右",⟨5,roleBodySite (file k) 5 rightRole "right_label" (.string "既定右"),true⟩⟩
  else ⟨"明示右",⟨9,implBodySite (file k) 9 (rightImpl k) "right_label" (.string "明示右"),false⟩⟩

def prod (k : Bool) : ProducerOrigin :=
  ⟨"seed","one",0,10,pairImpl k,6,pairRole k,"a",leftScope,rightScope,
    ⟨8,leftImpl k,4,leftRole,"out",.outVar "x",leftType k,leftText k⟩,
    ⟨9,rightImpl k,5,rightRole,"note",.named "azure",rightType k,rightText k⟩,
    "out",.outVar "x","rose","one",2,if k then some (res k) else none⟩

def endSeat (k : Bool) : Seat := ⟨12,rowAt (file k) 12,true⟩
def endText (k : Bool) : I122.BodyEvidence :=
  let body := if k then "保つ" else "包む"
  let m := if k then "keep" else "label"
  ⟨body,⟨12,implBodySite (file k) 12 (endImpl k) m (.string body),false⟩⟩
def endInspection (k : Bool) : Inspection :=
  ⟨[writtenRoot (file k) 12 (endImpl k)] ++
    (if k then [] else [writtenItem (file k) 12 0 (res k).whereSite "LeftLabel"]),
    endText k,if k then none else some (res k)⟩
def evidence (k : Bool) : SourceEvidence :=
  ⟨proj k,prod k,[(endSeat k,endInspection k)],if k then none else some (res k)⟩
def claim (k : Bool) : Report :=
  ⟨14,15,10,if k then .kept 12 else .rejectedK2⟩

def labelDefault : String := "enum seed = one\n\nenum stone = one\n\nenum rose = one\n\nenum azure = one\n\nrole LeftLabel 'x:\n    type out = rose\n    our x.left_label: () -> str\n    our x.left_label u = \"既定左\"\n\nrole RightLabel 'x:\n    type note = azure\n    our x.right_label: () -> str\n    our x.right_label u = \"既定右\"\n\nrole PairLabel 'x:\n    type out\n    our x.make_ready: () -> out\n\nimpl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"\n\nimpl LeftLabel seed\n\nimpl RightLabel seed:\n    type note = azure\n    our x.right_label u = \"明示右\"\n\nimpl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(note = azure)\n    type out = 'x\n    our x.make_ready u = rose::one\n\nrole Label 'x:\n    type out\n    our x.label: () -> str\n\nimpl Label (list 'a):\n    where 'a: LeftLabel\n    type out = list 'a::out\n    our x.label u = \"包む\"\n\nmy loop(n: rose) = {next: loop n}\n\nmy prepared = [seed::one].make_ready ()\nmy finalized = [loop prepared].label ()\n"
def keepExplicit : String := "enum seed = one\n\nenum stone = one\n\nenum rose = one\n\nenum azure = one\n\nrole LeftLabel 'x:\n    type out = rose\n    our x.left_label: () -> str\n    our x.left_label u = \"既定左\"\n\nrole RightLabel 'x:\n    type note = azure\n    our x.right_label: () -> str\n    our x.right_label u = \"既定右\"\n\nrole PairLabel 'x:\n    type out\n    type witness\n    our x.make_ready: () -> out\n\nimpl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"\n\nimpl LeftLabel seed:\n    type out = rose\n    our x.left_label u = \"明示左\"\n\nimpl RightLabel seed\n\nimpl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(note = azure)\n    type out = 'x\n    type witness = list 'a::out\n    our x.make_ready u = rose::one\n\nrole Keep 'x:\n    our x.keep: () -> str\n\nimpl Keep (list 'a):\n    our x.keep u = \"保つ\"\n\nmy loop(n: rose) = {next: loop n}\n\nmy prepared = [seed::one].make_ready ()\nmy finalized = [loop prepared].keep ()\n"
def undeclaredMember : String := "enum seed = one\n\nenum stone = one\n\nenum rose = one\n\nenum azure = one\n\nrole LeftLabel 'x:\n    type out = rose\n    our x.left_label: () -> str\n    our x.left_label u = \"既定左\"\n\nrole RightLabel 'x:\n    type note = azure\n    our x.right_label: () -> str\n    our x.right_label u = \"既定右\"\n\nrole PairLabel 'x:\n    type out\n    our x.make_ready: () -> out\n\nimpl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"\n\nimpl LeftLabel seed\n\nimpl RightLabel seed:\n    type note = azure\n    our x.right_label u = \"明示右\"\n\nimpl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(note = azure)\n    type out = 'x\n    our x.make_ready u = rose::one\n\nrole Label 'x:\n    type out\n    our x.label: () -> str\n\nimpl Label (list 'a):\n    where 'a: LeftLabel\n    type out = list 'a::ghost\n    our x.label u = \"包む\"\n\nmy loop(n: rose) = {next: loop n}\n\nmy prepared = [seed::one].make_ready ()\nmy finalized = [loop prepared].label ()\n"
def wrongExplicitBody : String := "enum seed = one\n\nenum stone = one\n\nenum rose = one\n\nenum azure = one\n\nrole LeftLabel 'x:\n    type out = rose\n    our x.left_label: () -> str\n    our x.left_label u = \"既定左\"\n\nrole RightLabel 'x:\n    type note = azure\n    our x.right_label: () -> str\n    our x.right_label u = \"既定右\"\n\nrole PairLabel 'x:\n    type out\n    type witness\n    our x.make_ready: () -> out\n\nimpl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"\n\nimpl LeftLabel seed:\n    type out = rose\n    our x.left_label u = rose::one\n\nimpl RightLabel seed\n\nimpl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(note = azure)\n    type out = 'x\n    type witness = list 'a::out\n    our x.make_ready u = rose::one\n\nrole Keep 'x:\n    our x.keep: () -> str\n\nimpl Keep (list 'a):\n    our x.keep u = \"保つ\"\n\nmy loop(n: rose) = {next: loop n}\n\nmy prepared = [seed::one].make_ready ()\nmy finalized = [loop prepared].keep ()\n"
def wrongImplType : String := "enum seed = one\n\nenum stone = one\n\nenum rose = one\n\nenum azure = one\n\nrole LeftLabel 'x:\n    type out = rose\n    our x.left_label: () -> str\n    our x.left_label u = \"既定左\"\n\nrole RightLabel 'x:\n    type note = azure\n    our x.right_label: () -> str\n    our x.right_label u = \"既定右\"\n\nrole PairLabel 'x:\n    type out\n    type witness\n    our x.make_ready: () -> out\n\nimpl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"\n\nimpl LeftLabel seed:\n    type wrong = rose\n    our x.left_label u = \"明示左\"\n\nimpl RightLabel seed\n\nimpl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(note = azure)\n    type out = 'x\n    type witness = list 'a::out\n    our x.make_ready u = rose::one\n\nrole Keep 'x:\n    our x.keep: () -> str\n\nimpl Keep (list 'a):\n    our x.keep u = \"保つ\"\n\nmy loop(n: rose) = {next: loop n}\n\nmy prepared = [seed::one].make_ready ()\nmy finalized = [loop prepared].keep ()\n"

def fixtureText (k : Bool) : String := if k then keepExplicit else labelDefault

theorem two_real_files_have_canonical_bytes (k : Bool) :
    Canonical (fixtureText k).toUTF8 15 (file k) := by
  cases k <;> refine ⟨?_,rfl,by decide,by decide,by decide,by decide⟩ <;> congr 1

private theorem ground_fixture (k : Bool) :
    ProducerWritten (file k) (proj k) (prod k) := by
  have ep := (enum_lookup_iff (file k) "seed" "one" 0).mp (by cases k <;> decide)
  have ei := (enum_lookup_iff (file k) "rose" "one" 2).mp (by cases k <;> decide)
  have wp := (selected_iff (file k) (.root "make_ready") 10).mp (by cases k <;> decide)
  have wr := (role_lookup_iff (file k) "PairLabel" 6 (pairRole k)).mp (by cases k <;> decide)
  have wL := (selected_iff (file k) (.child "LeftLabel" "seed") 8).mp (by cases k <;> decide)
  have wR := (selected_iff (file k) (.child "RightLabel" "seed") 9).mp (by cases k <;> decide)
  have rL := (role_lookup_iff (file k) "LeftLabel" 4 leftRole).mp (by cases k <;> decide)
  have rR := (role_lookup_iff (file k) "RightLabel" 5 rightRole).mp (by cases k <;> decide)
  have tL := (effective_type_iff (file k) 8 4 leftRole (leftImpl k) "out" (leftType k)).mp
    (by cases k <;> decide)
  have tR := (effective_type_iff (file k) 9 5 rightRole (rightImpl k) "note" (rightType k)).mp
    (by cases k <;> decide)
  have bL := (effective_body_iff (file k) 8 4 leftRole (leftImpl k) (leftText k)).mp
    (by cases k <;> decide)
  have bR := (effective_body_iff (file k) 9 5 rightRole (rightImpl k) (rightText k)).mp
    (by cases k <;> decide)
  refine ⟨rfl,ep,wp,rfl,rfl,wr,rfl,rfl,rfl,rfl,rfl,rfl,
    ⟨rfl,wL,rfl,rL,rfl,rfl,tL,bL⟩,⟨rfl,wR,rfl,rR,rfl,rfl,tR,bR⟩,?_,ei,?_⟩
  · refine ⟨fun n => if n = "x" then some "rose" else none,?_,?_,?_,?_⟩
    · cases k <;> rfl
    · cases k <;> rfl
    · rfl
    · intro u hu
      left
      by_cases e : u = "x"
      · simp [prod,e]
      · simp [e] at hu
  · cases k
    case false => exact ⟨by decide,rfl,rfl⟩
    case true =>
      refine ⟨rfl,rfl,by decide,rfl,rfl,?_,Or.inl ⟨rfl,rfl,rfl⟩⟩
      exact (reservation_iff (file true) (proj true) (pairImpl true) (res true)).mp
        (by decide)

private theorem end_demand (k : Bool) :
    DemandWritten (file k) (proj k) (endSeat k) (endInspection k) := by
  have role := (role_lookup_iff (file k) (endImpl k).role 11 (endRole k)).mp (by cases k <;> decide)
  have body := (effective_body_iff (file k) 12 11 (endRole k) (endImpl k) (endText k)).mp
    (by cases k <;> decide)
  refine ⟨endImpl k,11,endRole k,"a",rfl,by cases k <;> rfl,role,body,?_⟩
  cases k
  case true => exact Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩
  case false =>
    exact Or.inr ⟨labelScope,res false,rfl,rfl,rfl,rfl,rfl,rfl,
      (reservation_iff (file false) (proj false) (endImpl false) (res false)).mp
        (by decide),rfl,rfl⟩

private theorem end_election (k : Bool) :
    Wins (file k) (.root (file k).consumer.method) 12 :=
  (selected_iff (file k) (.root (file k).consumer.method) 12).mp (by cases k <;> decide)

private theorem end_all (k : Bool) :
    DemandsWritten (file k) (proj k) (evidence k).demands := by
  have seat := (scan_iff (file k) (.root (file k).consumer.method) 12 (endSeat k)).mp
    (by cases k <;> decide)
  constructor
  · simp [evidence]
  · constructor
    · intro u h
      have eq : u = (endSeat k,endInspection k) := by simpa [evidence] using h
      subst u
      exact ⟨seat.2,rfl,end_demand k⟩
    · intro s h yes
      have own := (end_election k).2 s h yes
      have pos := h.1
      have eq : s = endSeat k := by cases s; simp_all [endSeat]
      subst s
      exact ⟨endInspection k,by simp [evidence]⟩

theorem both_original_fixtures_have_all_authored_premises (k : Bool) :
    Authored (file k) (claim k) (evidence k) := by
  have proj := (projection_lookup_iff (file k) (proj k)).mp (by cases k <;> decide)
  refine ⟨proj,ground_fixture k,by cases k <;> unfold I121.WrittenRecUse <;> decide,rfl,rfl,rfl,rfl,end_all k,?_⟩
  cases k
  case true =>
    refine ⟨⟨res true,rfl⟩,?_,end_election true,rfl⟩
    intro v h
    have eq : v = (endSeat true,endInspection true) := by simpa [evidence] using h
    subst v
    rfl
  case false =>
    refine ⟨rfl,res false,(endSeat false,endInspection false),by simp [evidence],rfl,?_,rfl⟩
    intro v h _
    simpa [evidence] using h

theorem fixed_proposition_applied_to_the_actual_bytes
    (fixed : ScopedCanonicalProjectionRecursiveReleaseI123) (k : Bool) :
    ∃ w, ExactWire (file k) (evidence k) w ∧
       checkOriginal (fixtureText k).toUTF8 15 (claim k) w = true :=
  (fixed _ _).1 _ (two_real_files_have_canonical_bytes k) _ _
    (both_original_fixtures_have_all_authored_premises k)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.Fixtures
