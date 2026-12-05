import Yulang.GeneralDeclarativeI65I74SurfaceA2I134DelayAgreement655

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C656Fixture

def contents : String := include_str "fixtures/retained-field.yu"
def fixture : OriginalFile := ⟨"a.yu",contents.toUTF8⟩
def files : List OriginalFile := [fixture]
def q : OriginalOccurrence := ⟨"a.yu",13⟩

def blocks : List Block := [
  ⟨"enum e = t",⟨"a.yu",0,0,10⟩⟩,
  ⟨"role L 'x:\n    type a = e\n    our x.l: () -> str\n    our x.l u = \"\"",⟨"a.yu",1,12,79⟩⟩,
  ⟨"role R 'x:\n    type b = e\n    our x.r: () -> str\n    our x.r u = \"\"",⟨"a.yu",2,81,148⟩⟩,
  ⟨"role P 'x:\n    type n\n    type w\n    our x.p: () -> n",⟨"a.yu",3,150,203⟩⟩,
  ⟨"impl L e",⟨"a.yu",4,205,213⟩⟩,
  ⟨"impl R e",⟨"a.yu",5,215,223⟩⟩,
  ⟨"impl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t",⟨"a.yu",6,225,350⟩⟩,
  ⟨"struct A 'r { f: () -> ['r] bool }",⟨"a.yu",7,352,386⟩⟩,
  ⟨"act E:\n    our o: () -> bool",⟨"a.yu",8,388,416⟩⟩,
  ⟨"my f () = E::o()",⟨"a.yu",9,418,434⟩⟩,
  ⟨"my x = A { f: f }",⟨"a.yu",10,436,453⟩⟩,
  ⟨"my j(k: e) = {n: j k}",⟨"a.yu",11,455,476⟩⟩,
  ⟨"my a = [e::t].p ()\nmy b = ({v: \\z -> \"k\"}).v (x)",⟨"a.yu",12,478,526⟩⟩]

def entry : ReadEntry := ⟨fixture,[],[],[],blocks⟩

def body : String := String.intercalate "\n\n" (blocks.map (·.text))

set_option maxRecDepth 38000
set_option cbv.maxSteps 15000000
set_option maxHeartbeats 90000000
attribute [local cbv_eval] String.contains_char_eq

theorem fixture_spelling : contents = body ++ "\n" := by rfl

private def cleanScan : List Char → Bool
  | [] => true
  | [x] => x != '\n'
  | x :: y :: ys => (x != '\n' || y != '\n') && cleanScan (y :: ys)

private theorem clean_scan_exact (xs : List Char) : cleanScan xs = true ↔ CleanBlock622 xs := by
  induction xs with
  | nil => simp [cleanScan,CleanBlock622]
  | cons x xs ih =>
    cases xs with
    | nil => simp [cleanScan,CleanBlock622]
    | cons y ys =>
      simp [cleanScan,CleanBlock622,ih]

theorem fixture_clean : ∀ s ∈ blocks.map (·.text), CleanBlock622 s.toList := by
  intro s mem
  simp only [blocks,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply (clean_scan_exact _).mp; cbv

end C656Fixture
