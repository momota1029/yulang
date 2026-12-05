import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Goal648
import Audit.I126C635DirectFixture

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643

set_option maxRecDepth 90000
set_option maxHeartbeats 12000000

/-- Original fixture bundle, compared byte-for-byte to the external files. -/
def nestedFiles648 : List OriginalFile := [
  ⟨"entry.yu","mod nestedgood;\n\nmod nestedother;\n\nenum seed = one\n\nenum stone = one\n\nenum rose = one\n\nenum azure = one\n\nrole LeftLabel 'x:\n    type out = rose\n    our x.left_label: () -> str\n    our x.left_label u = \"既定左\"\n\nrole RightLabel 'x:\n    type note = azure\n    our x.right_label: () -> str\n    our x.right_label u = \"既定右\"\n\nrole PairLabel 'x:\n    type out\n    type witness\n    our x.make_ready: () -> out\n\nimpl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"\n\nimpl LeftLabel seed:\n    type out = rose\n    our x.left_label u = \"明示左\"\n\nimpl RightLabel seed\n\nimpl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(note = azure)\n    type out = 'x\n    type witness = list 'a::out\n    our x.make_ready u = rose::one\n\nrole Visit 'x 'y:\n    our x.view: 'y -> str\n\nmy loop(n: rose) = {next: loop n}\n\nmy prepared = [seed::one].make_ready ()\nmy finalized = ({n: loop prepared}).view (rose::one)\n".toUTF8⟩,
  ⟨"nestedgood.yu","our impl Visit ({n: 'a}) rose:\n    our x.view y = \"選ぶ\"\n".toUTF8⟩,
  ⟨"nestedother.yu","our impl Visit ({n: ({m: 'a})}) azure:\n    our x.view y = \"別\"\n".toUTF8⟩
]

/-- Original fixture bundle, compared byte-for-byte to the external files. -/
def directFiles648 : List OriginalFile := [
  ⟨"entry.yu","mod directgood;\n\nmod directother;\n\nenum seed = one\n\nenum stone = one\n\nenum rose = one\n\nenum azure = one\n\nrole LeftLabel 'x:\n    type out = rose\n    our x.left_label: () -> str\n    our x.left_label u = \"既定左\"\n\nrole RightLabel 'x:\n    type note = azure\n    our x.right_label: () -> str\n    our x.right_label u = \"既定右\"\n\nrole PairLabel 'x:\n    type out\n    type witness\n    our x.make_ready: () -> out\n\nimpl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"\n\nimpl LeftLabel seed:\n    type out = rose\n    our x.left_label u = \"明示左\"\n\nimpl RightLabel seed\n\nimpl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(note = azure)\n    type out = 'x\n    type witness = list 'a::out\n    our x.make_ready u = rose::one\n\nrole Visit 'x 'y:\n    our x.view: 'y -> str\n\nmy loop(n: rose) = {next: loop n}\n\nmy prepared = [seed::one].make_ready ()\nmy finalized = (rose::one).view (loop prepared)\n".toUTF8⟩,
  ⟨"directgood.yu","our impl Visit rose ({n: 'a}):\n    our x.view y = \"選ぶ\"\n".toUTF8⟩,
  ⟨"directother.yu","our impl Visit ({n: ({m: 'a})}) azure:\n    our x.view y = \"別\"\n".toUTF8⟩
]

def nestedSource648 : MethodSource643 :=
  .second Nested631.file Nested631.proj Nested631.origin Nested631.leftShape Nested631.rightShape

def directSource648 : MethodSource643 :=
  .second directRight635 Nested631.proj Nested631.origin (.nominal "rose") directRightShape635

theorem nested_old_written648 :
    SourceWritten645 Nested631.file.emit.toUTF8 Nested631.file.consumerRow nestedSource648 := by
  obtain ⟨p,g,re,an,ar,l,r,lane,old,wide,decl,_,_⟩ := Nested631.nested_file_has_all_raw_premises
  refine ⟨⟨Nested631.nested_file_is_canonical,?_,
    ⟨p,g,re,an,ar,l,r,lane,old,wide,decl⟩⟩,trivial⟩
  intro lab callee binding h
  have t : ("n" : String) = lab := WrittenArg.record.inj h |>.1
  subst lab
  decide

theorem direct_old_written648 :
    SourceWritten645 directRight635.emit.toUTF8 directRight635.consumerRow directSource648 := by
  refine ⟨⟨⟨rfl,direct_right_canonical635.2⟩,?_,direct_right_written635⟩,trivial⟩
  intro lab callee binding h
  cases h


def authoredSite648 : OriginalOccurrence := ⟨"entry.yu",16⟩

/-- A kernel-checked application of the written semantic witness to the
multifile target. The executable replay below checks the concrete
projection of the external fixture; it does not replace this premise
with a compiler-produced report or an assumed elected dictionary. -/
theorem apply_nested_prepared648 (goal : ScopedKnownDirectVisibilityI131648) (p : PackedEntry)
    (prepared : prepareEntry648 nestedFiles648 authoredSite648 = some p)
    (same : p.emit.toUTF8 = Nested631.file.emit.toUTF8)
    (atRow : p.blocks.length = Nested631.file.consumerRow) :
    ∃ r w out, AnswerWritten646 p.emit.toUTF8 p.blocks.length nestedSource648 r w ∧
      TracedAnswerWritten nestedFiles648 p r w out ∧
      checkPilot648 nestedFiles648 authoredSite648 out = true := by
  apply (goal nestedFiles648 authoredSite648).1 p nestedSource648
    ((prepare_entry_exact _ _ _).mp prepared)
  rw [same,atRow]
  exact nested_old_written648

theorem apply_direct_prepared648 (goal : ScopedKnownDirectVisibilityI131648) (p : PackedEntry)
    (prepared : prepareEntry648 directFiles648 authoredSite648 = some p)
    (same : p.emit.toUTF8 = directRight635.emit.toUTF8)
    (atRow : p.blocks.length = directRight635.consumerRow) :
    ∃ r w out, AnswerWritten646 p.emit.toUTF8 p.blocks.length directSource648 r w ∧
      TracedAnswerWritten directFiles648 p r w out ∧
      checkPilot648 directFiles648 authoredSite648 out = true := by
  apply (goal directFiles648 authoredSite648).1 p directSource648
    ((prepare_entry_exact _ _ _).mp prepared)
  rw [same,atRow]
  exact direct_old_written648

private def readBundle648 (dir : String) (namePaths : List (String × String)) :
    IO (List OriginalFile) :=
  namePaths.mapM fun (n,path) => do
    return ⟨path,← IO.FS.readBinFile (dir ++ "/" ++ n ++ ".yu")⟩

private def sameBundle648 (a b : List OriginalFile) : Bool :=
  a.length == b.length &&
    (a.zip b).all (fun (x,y) => x.path == y.path && decide (x.bytes = y.bytes))

private def assertLog648 (ok : Bool) (name : String) : IO Unit :=
  if ok then IO.println ("PASS " ++ name) else throw (IO.userError ("FAIL " ++ name))

def main (args : List String) : IO Unit := do
  let d := args.headD "../notes/design/i131-c648/fixtures"
  let a ← readBundle648 d [("entry-kernel","entry.yu"),("nestedgood","nestedgood.yu"),("nestedother","nestedother.yu")]
  let b ← readBundle648 d [("entry-kernel-k2","entry.yu"),("directgood","directgood.yu"),("directother","directother.yu")]
  assertLog648 (sameBundle648 a nestedFiles648 && sameBundle648 b directFiles648) "six external UTF-8 files match authored bundle literals"
  let some x := prepareEntry648 a authoredSite648 | throw (IO.userError "nested prepare")
  let some y := prepareEntry648 b authoredSite648 | throw (IO.userError "direct prepare")
  assertLog648 (decide (x.emit.toUTF8 = Nested631.file.emit.toUTF8) &&
    x.blocks.length == Nested631.file.consumerRow) "selected-entry projection equals the independent C631/C635 nested file and occurrence"
  assertLog648 (decide (y.emit.toUTF8 = directRight635.emit.toUTF8) &&
    y.blocks.length == directRight635.consumerRow) "K2-entry projection equals the independent C635 direct-right file and occurrence"
  let some (.role z w tr) := runPilot648 a authoredSite648 | throw (IO.userError "nested replay")
  assertLog648 (checkPilot648 a authoredSite648 (.role z w tr) &&
    tr.selected.any (fun p => p.path == "nestedgood.yu" && p.row == 0))
    "same nested file bundle gives the authenticated selected dictionary"
  let some (.role z w tr) := runPilot648 b authoredSite648 | throw (IO.userError "direct replay")
  assertLog648 (checkPilot648 b authoredSite648 (.role z w tr) &&
    z.election == some .rejectedK2 && tr.selected.isNone)
    "same direct file bundle gives K2 without a selected dictionary"

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131


def main (args : List String) : IO Unit :=
  Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.main args
