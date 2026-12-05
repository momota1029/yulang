import FramedFiles

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C656OrdinaryData

def entryText : String := include_str "fixtures/ordinary-kept.yu"
def childText : String := include_str "fixtures/ingress-public.yu"
def entryFile : OriginalFile := ⟨"e.yu",entryText.toUTF8⟩
def childFile : OriginalFile := ⟨"h.yu",childText.toUTF8⟩
def bundle : List OriginalFile := [entryFile,childFile]
def q : OriginalOccurrence := ⟨"e.yu",15⟩

def entryBlocks : List Block := [
⟨"mod h;",⟨"e.yu",0,0,6⟩⟩,⟨"enum e = t",⟨"e.yu",1,8,18⟩⟩,⟨"role L 'x:\n    type a = e\n    our x.l: () -> str\n    our x.l u = \"\"",⟨"e.yu",2,20,87⟩⟩,⟨"role R 'x:\n    type b = e\n    our x.r: () -> str\n    our x.r u = \"\"",⟨"e.yu",3,89,156⟩⟩,⟨"role P 'x:\n    type n\n    type w\n    our x.p: () -> n",⟨"e.yu",4,158,211⟩⟩,⟨"impl L e",⟨"e.yu",5,213,221⟩⟩,⟨"impl R e",⟨"e.yu",6,223,231⟩⟩,⟨"impl P (list 'a):\n    where 'a: L(a = 'z)\n    where 'a: R(b = e)\n    type n = 'z\n    type w = list 'a::a\n    our x.p u = e::t",⟨"e.yu",7,233,358⟩⟩,⟨"role V 'x 'y:\n    our x.v: 'y -> str",⟨"e.yu",8,360,396⟩⟩,⟨"struct A 'r { f: () -> ['r] bool }",⟨"e.yu",9,398,432⟩⟩,⟨"act E:\n    our o: () -> bool",⟨"e.yu",10,434,462⟩⟩,⟨"my f () = E::o()",⟨"e.yu",11,464,480⟩⟩,⟨"my x = A { f: f }",⟨"e.yu",12,482,499⟩⟩,⟨"my j(k: e) = {n: j k}",⟨"e.yu",13,501,522⟩⟩,⟨"my a = [e::t].p ()\nmy b = ({n: j a}).v (x)",⟨"e.yu",14,524,566⟩⟩]
def childBlocks : List Block := [
⟨"our impl V ({n: 'a}) (A 'r):\n    our x.v y = \"\"",⟨"h.yu",0,0,47⟩⟩]

def child : DirectChild := ⟨"h",⟨"e.yu",0,0,6⟩,childFile,childBlocks⟩
def root : ReadEntry := ⟨entryFile,entryBlocks.take 1,[child],[],entryBlocks.drop 1⟩

end C656OrdinaryData
