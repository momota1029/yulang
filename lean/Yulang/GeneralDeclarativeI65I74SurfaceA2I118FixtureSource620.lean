import Yulang.GeneralDeclarativeI65I74SurfaceA2I118ByteSites620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118.Examples
open I118
open SurfaceA1Goal570 (Span Located receiverType itemType)

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def positiveBytes : ByteArray := "enum seed = one\n\nenum stone = one\n\nenum rose = one\n\nenum azure = one\n\nrole LeftLabel 'x:\n    type out\n    our x.left_label: () -> str\n\nrole RightLabel 'x:\n    type out\n    our x.right_label: () -> str\n\nrole PairLabel 'x:\n    type out\n    our x.pair_label: () -> str\n\nimpl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"\n\nimpl LeftLabel seed:\n    type out = rose\n    our x.left_label u = \"left\"\n\nimpl RightLabel seed:\n    type out = azure\n    our x.right_label u = \"right\"\n\nimpl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(out = azure)\n    type out = 'x\n    our x.pair_label u = \"ひとつ\"\n\nmy tagged = [seed::one].pair_label ()\n".toByteArray
def swappedBytes : ByteArray := "enum seed = one\n\nenum stone = one\n\nenum rose = one\n\nenum azure = one\n\nrole LeftLabel 'x:\n    type out\n    our x.left_label: () -> str\n\nrole RightLabel 'x:\n    type out\n    our x.right_label: () -> str\n\nrole PairLabel 'x:\n    type out\n    our x.pair_label: () -> str\n\nimpl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"\n\nimpl LeftLabel seed:\n    type out = rose\n    our x.left_label u = \"left\"\n\nimpl RightLabel seed:\n    type out = azure\n    our x.right_label u = \"right\"\n\nimpl PairLabel (list 'a):\n    where 'a: RightLabel(out = azure)\n    where 'a: LeftLabel(out = 'x)\n    type out = 'x\n    our x.pair_label u = \"ひとつ\"\n\nmy tagged = [seed::one].pair_label ()\n".toByteArray
def late_mismatchBytes : ByteArray := "enum seed = one\n\nenum stone = one\n\nenum rose = one\n\nenum azure = one\n\nrole LeftLabel 'x:\n    type out\n    our x.left_label: () -> str\n\nrole RightLabel 'x:\n    type out\n    our x.right_label: () -> str\n\nrole PairLabel 'x:\n    type out\n    our x.pair_label: () -> str\n\nimpl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"\n\nimpl LeftLabel seed:\n    type out = rose\n    our x.left_label u = \"left\"\n\nimpl RightLabel seed:\n    type out = azure\n    our x.right_label u = \"right\"\n\nimpl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(out = rose)\n    type out = 'x\n    our x.pair_label u = \"ひとつ\"\n\nmy tagged = [seed::one].pair_label ()\n".toByteArray
def overlapBytes : ByteArray := "enum seed = one\n\nenum stone = one\n\nenum rose = one\n\nenum azure = one\n\nrole LeftLabel 'x:\n    type out\n    our x.left_label: () -> str\n\nrole RightLabel 'x:\n    type out\n    our x.right_label: () -> str\n\nrole PairLabel 'x:\n    type out\n    our x.pair_label: () -> str\n\nimpl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"\n\nimpl LeftLabel seed:\n    type out = rose\n    our x.left_label u = \"left\"\n\nimpl LeftLabel seed:\n    type out = azure\n    our x.left_label u = \"overlap\"\n\nimpl RightLabel seed:\n    type out = azure\n    our x.right_label u = \"right\"\n\nimpl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(out = azure)\n    type out = 'x\n    our x.pair_label u = \"ひとつ\"\n\nmy tagged = [seed::one].pair_label ()\n".toByteArray

def whereL : Where := ⟨"a","LeftLabel","out",.outVar "x"⟩
def whereR : Where := ⟨"a","RightLabel","out",.named "azure"⟩
def mismatchWhereR : Where := ⟨"a","RightLabel","out",.named "rose"⟩
def parent : Impl :=
  ⟨"PairLabel",.list "a",some whereL,some ⟨"out",.outVar "x"⟩,"x","pair_label","u","ひとつ"⟩
def left : Impl := ⟨"LeftLabel",.named "seed",none,some ⟨"out",.named "rose"⟩,"x","left_label","u","left"⟩
def right : Impl := ⟨"RightLabel",.named "seed",none,some ⟨"out",.named "azure"⟩,"x","right_label","u","right"⟩
def lost : Impl := ⟨"LeftLabel",.named "stone",none,some ⟨"out",.named "azure"⟩,"x","left_label","u","stone"⟩
def ambiguous : Impl := ⟨"LeftLabel",.named "seed",none,some ⟨"out",.named "azure"⟩,"x","left_label","u","overlap"⟩
def c : Call := ⟨"tagged",.variant "seed" "one","pair_label"⟩
def pre : List Row := [
  ⟨.enum "seed" "one",none⟩, ⟨.enum "stone" "one",none⟩,
  ⟨.enum "rose" "one",none⟩, ⟨.enum "azure" "one",none⟩,
  ⟨.role ⟨"LeftLabel","x","x","left_label",some "out"⟩,none⟩,
  ⟨.role ⟨"RightLabel","x","x","right_label",some "out"⟩,none⟩,
  ⟨.role ⟨"PairLabel","x","x","pair_label",some "out"⟩,none⟩,
  ⟨.impl lost,none⟩,⟨.impl left,none⟩]

def locate : Nat → List Row → List (Located Row)
  | _, [] => []
  | n, v::vs =>
    let stop := n + v.spell.utf8ByteSize
    ⟨⟨n,stop⟩,v⟩ :: locate (stop+2) vs

def ordinary (l r : Where) (addOverlap := false) : File2 :=
  ⟨locate 0 (pre ++ (if addOverlap then [⟨.impl ambiguous,none⟩] else []) ++
    [⟨.impl right,none⟩,⟨.impl {parent with whereClause := some l},some r⟩,⟨.call c,none⟩])⟩

def f := ordinary whereL whereR
def swapped := ordinary whereR whereL
def late := ordinary whereL mismatchWhereR
def multiple := ordinary whereL whereR true
def s : Selection := ⟨10,8,9,2,3,2⟩

theorem positive_canonical : Canonical positiveBytes f := by
  refine ⟨?_,rfl,rfl⟩
  apply congrArg String.toByteArray
  rfl





theorem noRec_iff_ground {f : File2} : noRec f = true ↔ GroundOnly f := by
  unfold noRec GroundOnly
  rw [List.all_eq_true]
  constructor
  · intro h i r bad
    unfold atStmt File2.base at bad
    rw [List.getElem?_map] at bad
    cases hr : f.rows[i]? with
    | none => simp [hr] at bad
    | some a =>
      have isRec : a.value.base = .recursive r := by simpa [hr] using bad
      have nons := h a (List.mem_of_getElem? hr)
      simp [isRec] at nons
  · intro h a ha
    obtain ⟨i,hi,hr⟩ := List.getElem_of_mem ha
    cases tag : a.value.base
    all_goals try rfl
    rename_i rc
    exfalso
    apply h i rc
    unfold atStmt File2.base
    rw [List.getElem?_map,List.getElem?_eq_some_iff.mpr ⟨hi,hr⟩]
    simpa using tag

theorem positive_ground : GroundOnly f := noRec_iff_ground.mp (by rfl)
theorem positive_occurrence : ActualGroundCall f 11 c 0 := ⟨rfl, "seed","one",rfl,rfl⟩

theorem positive_in_independent_reference : PositiveAt f c "seed" s := by
  have rootWin : SourceWinner f (.root c.method) s.root := executable_winner_iff_source_winner.mp (by rfl)
  have leftWin : SourceWinner f (.child whereL.role "seed") s.left := executable_winner_iff_source_winner.mp (by rfl)
  have rightWin : SourceWinner f (.child whereR.role "seed") s.right := executable_winner_iff_source_winner.mp (by rfl)
  let env : String → Option String := fun x => if x = "x" then some "rose" else none
  exact ⟨⟨⟨⟨496,648⟩,⟨.impl parent,some whereR⟩⟩,
    ⟨⟨344,416⟩,⟨.impl left,none⟩⟩,⟨⟨418,494⟩,⟨.impl right,none⟩⟩,
    parent,left,right,whereL,whereR,⟨"out",.named "rose"⟩,⟨"out",.named "azure"⟩,⟨"out",.outVar "x"⟩,
    env,"rose","azure","rose",⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rootWin,leftWin,rightWin,rfl,rfl,⟨rfl,rfl⟩,rfl,⟨"one",rfl⟩,⟨"one",rfl⟩,⟨"one",rfl⟩⟩⟩

/-- Apply the *unchanged whole target* on genuine bytes; all premises
are supplied before assuming the pending universal theorem itself. -/
theorem apply_fixed_goal_to_the_genuine_two_child_file
    (h : ScopedCanonicalTwoWhereI118) :
    ∃ rpt w, ExactPhysical f 11 0 c "seed" s rpt w ∧ checkOriginal positiveBytes 11 rpt w = true :=
  h.2 positiveBytes f 11 c 0 "seed" "one" s positive_canonical positive_ground positive_occurrence rfl
    positive_in_independent_reference

/-- The concrete claim is authored independently of evaluate/checkOriginal. -/
def report : Report2 := ⟨⟨662,687⟩,⟨637,648⟩,⟨410,416⟩,⟨487,494⟩,dictionary s⟩
def writes : List ClaimedWrite :=
  [⟨10,.first,⟨526,555⟩,69,2⟩,⟨10,.second,⟨560,593⟩,82,3⟩,⟨10,.parent,⟨609,611⟩,68,2⟩]
def wire : Wire2 := ⟨[.root 11 ⟨662,687⟩,.namedItem 11 0 ⟨0,15⟩],[0,1],[],[],
  [⟨10,3,true⟩],[⟨7,0,false⟩,⟨8,1,true⟩],[⟨9,2,true⟩],writes,
  [(46,.singletonList 0),(47,.nominal 0),(69,.nominal 2),(82,.nominal 3),(68,.nominal 2)],[]⟩


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118.Examples
