import OrdinaryLoader
import FallbackMemberInput657

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C658Raw
set_option maxRecDepth 38000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 20000000
attribute [local cbv_eval] String.contains_char_eq

def entryText := include_str "fixtures/producer-entry.yu"
def entryFile : OriginalFile := ⟨"e.yu",entryText.toUTF8⟩
def childText := include_str "fixtures/producer-child.yu"
def childFile : OriginalFile := ⟨"h.yu",childText.toUTF8⟩
def files : List OriginalFile := [entryFile,childFile]
def q : OriginalOccurrence := ⟨"e.yu",15⟩
def tailBlock : Block :=
  ⟨"my a = [e::t].p ()\nmy b = ({w: \\z -> \"ok\"}).v (x)",⟨"e.yu",14,524,573⟩⟩
def finalBlock : Block := ⟨"my b = ({w: \\z -> \"ok\"}).v (x)",⟨"e.yu",15,543,573⟩⟩
def prefixBlocks : List Block := C656OrdinaryData.entryBlocks.take 14
def blocks : List Block := prefixBlocks ++ [tailBlock]
def childBlocks : List Block := [C657Fallback.fromChild]
def directChild : DirectChild := ⟨"h",⟨"e.yu",0,0,6⟩,childFile,childBlocks⟩
def root : ReadEntry := ⟨entryFile,blocks.take 1,[directChild],[],blocks.drop 1⟩
def atBlock (n : Nat) : Block := blocks[n]?.getD finalBlock
def rawTail := (finalBlock.text ++ "\n").toUTF8
def earlyText := "mod h;\n\nenum e = t\n\nrole L 'x:\n    type a = e\n    our x.l: () -> str\n    our x.l u = \"\"\n\nrole R 'x:\n    type b = e\n    our x.r: () -> str\n    our x.r u = \"\"\n\nrole P 'x:\n    type n\n    type w\n    our x.p: () -> n\n\nimpl L e\n\nimpl R e\n\nimpl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t\n\nrole V 'x 'y:\n    our x.v: 'y -> str\n\nstruct A 'r { f: () -> ['r] bool }\n\nact E:\n    our o: () -> bool\n\nmy f () = E::o()\n\nmy x = A { f: f }\n\nmy j(k: e) = {n: j k}\n\n"
def releaseLine := "my a = [e::t].p ()\n"
def sharedText := earlyText ++ releaseLine
def rawPrefix := sharedText.toUTF8
def oldTail := "my b = ({n: j a}).v (x)\n"

end C658Raw
