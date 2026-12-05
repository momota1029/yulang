import Audit.I131C649LiteralLayout
import Audit.I131C648SourceInstances
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000
def nestedRootParts649 : List String := [
  "mod nestedgood;",
  "mod nestedother;",
  "enum seed = one",
  "enum stone = one",
  "enum rose = one",
  "enum azure = one",
  "role LeftLabel 'x:\n    type out = rose\n    our x.left_label: () -> str\n    our x.left_label u = \"既定左\"",
  "role RightLabel 'x:\n    type note = azure\n    our x.right_label: () -> str\n    our x.right_label u = \"既定右\"",
  "role PairLabel 'x:\n    type out\n    type witness\n    our x.make_ready: () -> out",
  "impl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"",
  "impl LeftLabel seed:\n    type out = rose\n    our x.left_label u = \"明示左\"",
  "impl RightLabel seed",
  "impl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(note = azure)\n    type out = 'x\n    type witness = list 'a::out\n    our x.make_ready u = rose::one",
  "role Visit 'x 'y:\n    our x.view: 'y -> str",
  "my loop(n: rose) = {next: loop n}",
  "my prepared = [seed::one].make_ready ()\nmy finalized = ({n: loop prepared}).view (rose::one)"
]
def nestedRootFile649 : OriginalFile := ⟨"entry.yu",(originalRaw649 nestedRootParts649).toUTF8⟩
def nestedRootBlocks649 : List Block := [
  ⟨"mod nestedgood;", ⟨"entry.yu", 0, 0, 15⟩⟩,
  ⟨"mod nestedother;", ⟨"entry.yu", 1, 17, 33⟩⟩,
  ⟨"enum seed = one", ⟨"entry.yu", 2, 35, 50⟩⟩,
  ⟨"enum stone = one", ⟨"entry.yu", 3, 52, 68⟩⟩,
  ⟨"enum rose = one", ⟨"entry.yu", 4, 70, 85⟩⟩,
  ⟨"enum azure = one", ⟨"entry.yu", 5, 87, 103⟩⟩,
  ⟨"role LeftLabel 'x:\n    type out = rose\n    our x.left_label: () -> str\n    our x.left_label u = \"既定左\"", ⟨"entry.yu", 6, 105, 212⟩⟩,
  ⟨"role RightLabel 'x:\n    type note = azure\n    our x.right_label: () -> str\n    our x.right_label u = \"既定右\"", ⟨"entry.yu", 7, 214, 326⟩⟩,
  ⟨"role PairLabel 'x:\n    type out\n    type witness\n    our x.make_ready: () -> out", ⟨"entry.yu", 8, 328, 408⟩⟩,
  ⟨"impl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"", ⟨"entry.yu", 9, 410, 485⟩⟩,
  ⟨"impl LeftLabel seed:\n    type out = rose\n    our x.left_label u = \"明示左\"", ⟨"entry.yu", 10, 487, 564⟩⟩,
  ⟨"impl RightLabel seed", ⟨"entry.yu", 11, 566, 586⟩⟩,
  ⟨"impl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(note = azure)\n    type out = 'x\n    type witness = list 'a::out\n    our x.make_ready u = rose::one", ⟨"entry.yu", 12, 588, 771⟩⟩,
  ⟨"role Visit 'x 'y:\n    our x.view: 'y -> str", ⟨"entry.yu", 13, 773, 816⟩⟩,
  ⟨"my loop(n: rose) = {next: loop n}", ⟨"entry.yu", 14, 818, 851⟩⟩,
  ⟨"my prepared = [seed::one].make_ready ()\nmy finalized = ({n: loop prepared}).view (rose::one)", ⟨"entry.yu", 15, 853, 945⟩⟩
]
theorem nestedRoot_blocks649 : readOriginalBlocks nestedRootFile649 = some nestedRootBlocks649 := by
  rw [show nestedRootBlocks649 = originalLayout649 "entry.yu" nestedRootParts649 0 0 from rfl]
  apply read_original_canonical649
  · unfold nestedRootParts649; simp
  · intro a h; simp only [nestedRootParts649,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro a h; simp only [nestedRootParts649,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact penalty_clean649 (by decide)

def nestedGoodParts649 : List String := [
  "our impl Visit ({n: 'a}) rose:\n    our x.view y = \"選ぶ\""
]
def nestedGoodFile649 : OriginalFile := ⟨"nestedgood.yu",(originalRaw649 nestedGoodParts649).toUTF8⟩
def nestedGoodBlocks649 : List Block := [
  ⟨"our impl Visit ({n: 'a}) rose:\n    our x.view y = \"選ぶ\"", ⟨"nestedgood.yu", 0, 0, 58⟩⟩
]
theorem nestedGood_blocks649 : readOriginalBlocks nestedGoodFile649 = some nestedGoodBlocks649 := by
  rw [show nestedGoodBlocks649 = originalLayout649 "nestedgood.yu" nestedGoodParts649 0 0 from rfl]
  apply read_original_canonical649
  · unfold nestedGoodParts649; simp
  · intro a h; simp only [nestedGoodParts649,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl <;> decide
  · intro a h; simp only [nestedGoodParts649,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl <;> exact penalty_clean649 (by decide)

def nestedOtherParts649 : List String := [
  "our impl Visit ({n: ({m: 'a})}) azure:\n    our x.view y = \"別\""
]
def nestedOtherFile649 : OriginalFile := ⟨"nestedother.yu",(originalRaw649 nestedOtherParts649).toUTF8⟩
def nestedOtherBlocks649 : List Block := [
  ⟨"our impl Visit ({n: ({m: 'a})}) azure:\n    our x.view y = \"別\"", ⟨"nestedother.yu", 0, 0, 63⟩⟩
]
theorem nestedOther_blocks649 : readOriginalBlocks nestedOtherFile649 = some nestedOtherBlocks649 := by
  rw [show nestedOtherBlocks649 = originalLayout649 "nestedother.yu" nestedOtherParts649 0 0 from rfl]
  apply read_original_canonical649
  · unfold nestedOtherParts649; simp
  · intro a h; simp only [nestedOtherParts649,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl <;> decide
  · intro a h; simp only [nestedOtherParts649,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl <;> exact penalty_clean649 (by decide)

def directRootParts649 : List String := [
  "mod directgood;",
  "mod directother;",
  "enum seed = one",
  "enum stone = one",
  "enum rose = one",
  "enum azure = one",
  "role LeftLabel 'x:\n    type out = rose\n    our x.left_label: () -> str\n    our x.left_label u = \"既定左\"",
  "role RightLabel 'x:\n    type note = azure\n    our x.right_label: () -> str\n    our x.right_label u = \"既定右\"",
  "role PairLabel 'x:\n    type out\n    type witness\n    our x.make_ready: () -> out",
  "impl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"",
  "impl LeftLabel seed:\n    type out = rose\n    our x.left_label u = \"明示左\"",
  "impl RightLabel seed",
  "impl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(note = azure)\n    type out = 'x\n    type witness = list 'a::out\n    our x.make_ready u = rose::one",
  "role Visit 'x 'y:\n    our x.view: 'y -> str",
  "my loop(n: rose) = {next: loop n}",
  "my prepared = [seed::one].make_ready ()\nmy finalized = (rose::one).view (loop prepared)"
]
def directRootFile649 : OriginalFile := ⟨"entry.yu",(originalRaw649 directRootParts649).toUTF8⟩
def directRootBlocks649 : List Block := [
  ⟨"mod directgood;", ⟨"entry.yu", 0, 0, 15⟩⟩,
  ⟨"mod directother;", ⟨"entry.yu", 1, 17, 33⟩⟩,
  ⟨"enum seed = one", ⟨"entry.yu", 2, 35, 50⟩⟩,
  ⟨"enum stone = one", ⟨"entry.yu", 3, 52, 68⟩⟩,
  ⟨"enum rose = one", ⟨"entry.yu", 4, 70, 85⟩⟩,
  ⟨"enum azure = one", ⟨"entry.yu", 5, 87, 103⟩⟩,
  ⟨"role LeftLabel 'x:\n    type out = rose\n    our x.left_label: () -> str\n    our x.left_label u = \"既定左\"", ⟨"entry.yu", 6, 105, 212⟩⟩,
  ⟨"role RightLabel 'x:\n    type note = azure\n    our x.right_label: () -> str\n    our x.right_label u = \"既定右\"", ⟨"entry.yu", 7, 214, 326⟩⟩,
  ⟨"role PairLabel 'x:\n    type out\n    type witness\n    our x.make_ready: () -> out", ⟨"entry.yu", 8, 328, 408⟩⟩,
  ⟨"impl LeftLabel stone:\n    type out = azure\n    our x.left_label u = \"stone\"", ⟨"entry.yu", 9, 410, 485⟩⟩,
  ⟨"impl LeftLabel seed:\n    type out = rose\n    our x.left_label u = \"明示左\"", ⟨"entry.yu", 10, 487, 564⟩⟩,
  ⟨"impl RightLabel seed", ⟨"entry.yu", 11, 566, 586⟩⟩,
  ⟨"impl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(note = azure)\n    type out = 'x\n    type witness = list 'a::out\n    our x.make_ready u = rose::one", ⟨"entry.yu", 12, 588, 771⟩⟩,
  ⟨"role Visit 'x 'y:\n    our x.view: 'y -> str", ⟨"entry.yu", 13, 773, 816⟩⟩,
  ⟨"my loop(n: rose) = {next: loop n}", ⟨"entry.yu", 14, 818, 851⟩⟩,
  ⟨"my prepared = [seed::one].make_ready ()\nmy finalized = (rose::one).view (loop prepared)", ⟨"entry.yu", 15, 853, 940⟩⟩
]
theorem directRoot_blocks649 : readOriginalBlocks directRootFile649 = some directRootBlocks649 := by
  rw [show directRootBlocks649 = originalLayout649 "entry.yu" directRootParts649 0 0 from rfl]
  apply read_original_canonical649
  · unfold directRootParts649; simp
  · intro a h; simp only [directRootParts649,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro a h; simp only [directRootParts649,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact penalty_clean649 (by decide)

def directGoodParts649 : List String := [
  "our impl Visit rose ({n: 'a}):\n    our x.view y = \"選ぶ\""
]
def directGoodFile649 : OriginalFile := ⟨"directgood.yu",(originalRaw649 directGoodParts649).toUTF8⟩
def directGoodBlocks649 : List Block := [
  ⟨"our impl Visit rose ({n: 'a}):\n    our x.view y = \"選ぶ\"", ⟨"directgood.yu", 0, 0, 58⟩⟩
]
theorem directGood_blocks649 : readOriginalBlocks directGoodFile649 = some directGoodBlocks649 := by
  rw [show directGoodBlocks649 = originalLayout649 "directgood.yu" directGoodParts649 0 0 from rfl]
  apply read_original_canonical649
  · unfold directGoodParts649; simp
  · intro a h; simp only [directGoodParts649,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl <;> decide
  · intro a h; simp only [directGoodParts649,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl <;> exact penalty_clean649 (by decide)

def directOtherParts649 : List String := [
  "our impl Visit ({n: ({m: 'a})}) azure:\n    our x.view y = \"別\""
]
def directOtherFile649 : OriginalFile := ⟨"directother.yu",(originalRaw649 directOtherParts649).toUTF8⟩
def directOtherBlocks649 : List Block := [
  ⟨"our impl Visit ({n: ({m: 'a})}) azure:\n    our x.view y = \"別\"", ⟨"directother.yu", 0, 0, 63⟩⟩
]
theorem directOther_blocks649 : readOriginalBlocks directOtherFile649 = some directOtherBlocks649 := by
  rw [show directOtherBlocks649 = originalLayout649 "directother.yu" directOtherParts649 0 0 from rfl]
  apply read_original_canonical649
  · unfold directOtherParts649; simp
  · intro a h; simp only [directOtherParts649,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl <;> decide
  · intro a h; simp only [directOtherParts649,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl <;> exact penalty_clean649 (by decide)

theorem nested_bundle_exact649 : nestedFiles648 = [nestedRootFile649,nestedGoodFile649,nestedOtherFile649] := by
  rfl

theorem direct_bundle_exact649 : directFiles648 = [directRootFile649,directGoodFile649,directOtherFile649] := by
  rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
