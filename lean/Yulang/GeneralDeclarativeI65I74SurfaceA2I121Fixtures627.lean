import Yulang.GeneralDeclarativeI65I74SurfaceA2I121GraphProof627
import Yulang.GeneralDeclarativeI65I74SurfaceA2I121ProduceProof627
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119FixtureData622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
namespace Fixtures

set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

def labelRole : Role := ⟨"Label",some "out","label","str"⟩
def keepRole : Role := ⟨"Keep",none,"keep","str"⟩
def labelWhere : Clause := ⟨"a","Label","out",.outVar "r"⟩
def labelSeed : Imp := ⟨"Label",.named "seed",[],some ("out",.named "rose"),"label",.string "seed"⟩
def labelStone : Imp := ⟨"Label",.named "stone",[],some ("out",.named "azure"),"label",.string "stone"⟩
def labelList : Imp :=
  ⟨"Label",.listVar "a",[labelWhere],some ("out",.outVar "r"),"label",.string "pack"⟩
def keepList : Imp := ⟨"Keep",.listVar "a",[],none,"keep",.string "kept"⟩
def writtenRec : Rec := ⟨"loop","n","rose","next","loop","n"⟩

def decls : File :=
  [.enum "seed" "one",.enum "stone" "one",.enum "rose" "one",.enum "azure" "one",
   .role leftRole,.role rightRole,.role pairRole,.impl leftStone,.impl leftSeed,.impl rightSeed,.impl pairImpl,
   .role labelRole,.impl labelSeed,.impl labelStone,.impl labelList,.role keepRole,.impl keepList]

def document (method : String) : Document :=
  ⟨decls,writtenRec,makeCall,⟨"finalized","loop","prepared",method⟩⟩

def label : Document := document "label"
def keep : Document := document "keep"

def labelText : String := "enum seed = one\n\nenum stone = one\n\nenum rose = one\n\nenum azure = one\n\nrole LeftLabel 'x:\n    type out\n    our x.left_label: () -> str\n\nrole RightLabel 'x:\n    type out\n    our x.right_label: () -> str\n\nrole PairLabel 'x:\n    type out\n    our x.make_ready: () -> out\n\nimpl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"\n\nimpl LeftLabel seed:\n    type out = rose\n    our x.left_label u = \"左\"\n\nimpl RightLabel seed:\n    type out = azure\n    our x.right_label u = \"right\"\n\nimpl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(out = azure)\n    type out = 'x\n    our x.make_ready u = rose::one\n\nrole Label 'x:\n    type out\n    our x.label: () -> str\n\nimpl Label seed:\n    type out = rose\n    our x.label u = \"seed\"\n\nimpl Label stone:\n    type out = azure\n    our x.label u = \"stone\"\n\nimpl Label (list 'a):\n    where 'a: Label(out = 'r)\n    type out = 'r\n    our x.label u = \"pack\"\n\nrole Keep 'x:\n    our x.keep: () -> str\n\nimpl Keep (list 'a):\n    our x.keep u = \"kept\"\n\nmy loop(n: rose) = {next: loop n}\n\nmy prepared = [seed::one].make_ready ()\nmy finalized = [loop prepared].label ()\n"
def keepText : String := "enum seed = one\n\nenum stone = one\n\nenum rose = one\n\nenum azure = one\n\nrole LeftLabel 'x:\n    type out\n    our x.left_label: () -> str\n\nrole RightLabel 'x:\n    type out\n    our x.right_label: () -> str\n\nrole PairLabel 'x:\n    type out\n    our x.make_ready: () -> out\n\nimpl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"\n\nimpl LeftLabel seed:\n    type out = rose\n    our x.left_label u = \"左\"\n\nimpl RightLabel seed:\n    type out = azure\n    our x.right_label u = \"right\"\n\nimpl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(out = azure)\n    type out = 'x\n    our x.make_ready u = rose::one\n\nrole Label 'x:\n    type out\n    our x.label: () -> str\n\nimpl Label seed:\n    type out = rose\n    our x.label u = \"seed\"\n\nimpl Label stone:\n    type out = azure\n    our x.label u = \"stone\"\n\nimpl Label (list 'a):\n    where 'a: Label(out = 'r)\n    type out = 'r\n    our x.label u = \"pack\"\n\nrole Keep 'x:\n    our x.keep: () -> str\n\nimpl Keep (list 'a):\n    our x.keep u = \"kept\"\n\nmy loop(n: rose) = {next: loop n}\n\nmy prepared = [seed::one].make_ready ()\nmy finalized = [loop prepared].keep ()\n"

def labelBytes : ByteArray := labelText.toUTF8
def keepBytes : ByteArray := keepText.toUTF8

def claimLabel : Report := ⟨18,19,10,8,9,.rejectedK2⟩
def claimKeep : Report := ⟨18,19,10,8,9,.kept 16⟩

def producerOrigin : ProducerOrigin :=
  ⟨"seed","one",0,pairImpl,leftSeed,rightSeed,pairRole,leftRole,rightRole,leftWhere,rightWhere,
    "a","out",.outVar "x",2,3,2,"rose","azure","rose","one","one","one"⟩

def labelSeat : Seat := ⟨14,rowOffset label.registry 14,true⟩
def keepSeat : Seat := ⟨16,rowOffset keep.registry 16,true⟩

def labelPoints : List Point :=
  [rootPoint label labelSeat labelList,itemPoint label labelSeat labelList labelWhere]
def keepPoints : List Point := [rootPoint keep keepSeat keepList]
def labelDemands : List (Seat × List Point) := [(labelSeat,labelPoints)]
def keepDemands : List (Seat × List Point) := [(keepSeat,keepPoints)]

theorem label_canonical : Canonical labelBytes 19 label := by
  refine ⟨?_,rfl,by decide,by decide,by decide,by decide,by decide⟩
  congr 1

theorem keep_canonical : Canonical keepBytes 19 keep := by
  refine ⟨?_,rfl,by decide,by decide,by decide,by decide,by decide⟩
  congr 1

private theorem fixture_producer (m : String) (o : Outcome) :
    AuthoredProducer (document m) ⟨18,19,10,8,9,o⟩ producerOrigin := by
  refine {
    producer := rfl
    consumer := rfl
    singleton := rfl
    seed := (enum_lookup_matches_authored_position623 _ _ _ _).mp (by change enumOf label.registry "seed" = some (0,"one"); decide)
    root := (selected_roster_matches_source623 _ _ _).mp (by change selected (roster label.registry (.root "make_ready")) = some 10; decide)
    left := (selected_roster_matches_source623 _ _ _).mp (by change selected (roster label.registry (.child "LeftLabel" "seed")) = some 8; decide)
    right := (selected_roster_matches_source623 _ _ _).mp (by change selected (roster label.registry (.child "RightLabel" "seed")) = some 9; decide)
    rootRow := rfl
    leftRow := rfl
    rightRow := rfl
    head := rfl
    children := rfl
    leftBinder := rfl
    rightBinder := rfl
    rootOutput := rfl
    rootRole := (role_lookup_matches_authored_position623 _ _ _).mp (by change roleOf label.registry "PairLabel" = some pairRole; decide)
    rootAssoc := rfl
    rootResult := rfl
    rootMethod := rfl
    leftRole := (role_lookup_matches_authored_position623 _ _ _).mp (by change roleOf label.registry "LeftLabel" = some leftRole; decide)
    rightRole := (role_lookup_matches_authored_position623 _ _ _).mp (by change roleOf label.registry "RightLabel" = some rightRole; decide)
    leftAssoc := rfl
    rightAssoc := rfl
    leftResult := rfl
    rightResult := rfl
    leftMethod := rfl
    rightMethod := rfl
    leftChildren := rfl
    rightChildren := rfl
    leftOutput := rfl
    rightOutput := rfl
    leftBody := ⟨"左",rfl⟩
    rightBody := ⟨"right",rfl⟩
    leftEnum := (enum_lookup_matches_authored_position623 _ _ _ _).mp (by change enumOf label.registry "rose" = some (2,"one"); decide)
    rightEnum := (enum_lookup_matches_authored_position623 _ _ _ _).mp (by change enumOf label.registry "azure" = some (3,"one"); decide)
    reads := ?_
    ctorEnum := (enum_lookup_matches_authored_position623 _ _ _ _).mp (by change enumOf label.registry "rose" = some (2,"one"); decide)
    ctor := rfl }
  refine ⟨fun s => if s = "x" then some "rose" else none,rfl,rfl,rfl,?_⟩
  intro s nonempty
  by_cases h : s = "x"
  · subst s
    exact Or.inl rfl
  · simp [h] at nonempty

theorem label_demands_exact : AuthoredDemands label labelDemands := by
  have h := roster_matches_authored_order623 label.registry (.root "label")
  have tape : roster label.registry (.root "label") =
      [⟨12,rowOffset label.registry 12,false⟩,⟨13,rowOffset label.registry 13,false⟩,labelSeat] := by decide
  rw [tape] at h
  refine ⟨by simp [labelDemands],?_,?_⟩
  · intro entry mem
    have same : entry = (labelSeat,labelPoints) := by simpa [labelDemands] using mem
    subst entry
    refine ⟨(h.2 _).mp (by simp),rfl,labelList,labelRole,"a",rfl,rfl,?_,rfl,rfl,rfl,⟨"pack",rfl⟩,?_⟩
    · exact (role_lookup_matches_authored_position623 _ _ _).mp (by decide)
    · exact Or.inr ⟨labelWhere,"out","r",labelRole,rfl,rfl,rfl,rfl,rfl,
        (role_lookup_matches_authored_position623 _ _ _).mp (by decide),rfl,rfl⟩
  · intro s dec hit
    have elem := (h.2 s).mpr dec
    simp only [List.mem_cons,List.not_mem_nil,or_false] at elem
    rcases elem with rfl | rfl | rfl <;> simp [labelDemands] at hit ⊢

theorem keep_demands_exact : AuthoredDemands keep keepDemands := by
  have h := roster_matches_authored_order623 keep.registry (.root "keep")
  have tape : roster keep.registry (.root "keep") = [keepSeat] := by decide
  rw [tape] at h
  refine ⟨by simp [keepDemands],?_,?_⟩
  · intro entry mem
    have same : entry = (keepSeat,keepPoints) := by simpa [keepDemands] using mem
    subst entry
    refine ⟨(h.2 _).mp (by simp),rfl,keepList,keepRole,"a",rfl,rfl,?_,rfl,rfl,rfl,⟨"kept",rfl⟩,?_⟩
    · exact (role_lookup_matches_authored_position623 _ _ _).mp (by decide)
    · exact Or.inl ⟨rfl,rfl,rfl,rfl⟩
  · intro s dec _
    have elem := (h.2 s).mpr dec
    have eq : s = keepSeat := List.mem_singleton.mp elem
    subst s
    exact ⟨keepPoints,by simp [keepDemands]⟩

theorem label_authored : Authored label claimLabel producerOrigin labelDemands := by
  refine ⟨fixture_producer "label" .rejectedK2,?_,rfl,label_demands_exact,?_⟩
  · unfold WrittenRecUse
    decide
  · exact ⟨itemPoint label labelSeat labelList labelWhere,by simp [authoredPoints,labelDemands,labelPoints],rfl⟩

theorem keep_authored : Authored keep claimKeep producerOrigin keepDemands := by
  refine ⟨fixture_producer "keep" (.kept 16),?_,rfl,keep_demands_exact,?_⟩
  · unfold WrittenRecUse
    decide
  · constructor
    · intro x mem
      have eq : x = rootPoint keep keepSeat keepList := by simpa [authoredPoints,keepDemands,keepPoints] using mem
      rw [eq]
      rfl
    · exact (selected_roster_matches_source623 _ _ _).mp (by decide)

/-- Apply the frozen target itself (not merely component tests) to
both examples. Only that as-yet unproved target is hypothetical. -/
theorem both_real_sources_apply_to_the_frozen_target (h : ScopedCanonicalRecursiveReleaseI121) :
    (∃ w, ExactWire label claimLabel producerOrigin labelDemands w ∧
      checkOriginal labelBytes 19 claimLabel w = true) ∧
    (∃ w, ExactWire keep claimKeep producerOrigin keepDemands w ∧
      checkOriginal keepBytes 19 claimKeep w = true) :=
  ⟨(h labelBytes 19).1 _ label_canonical _ _ _ label_authored,
    (h keepBytes 19).1 _ keep_canonical _ _ _ keep_authored⟩

end Fixtures
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
