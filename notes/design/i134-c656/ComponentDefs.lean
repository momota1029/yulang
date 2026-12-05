import OriginalSlice
import ProducePacket

open C656Fixture C656ProducePacket C656Slices
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open I125Upper643 I133

namespace C656UpperComponents

set_option maxRecDepth 36000
set_option cbv.maxSteps 17000000
set_option maxHeartbeats 90000000
attribute [local cbv_eval] String.contains_char_eq

def finalBlock : Block := ⟨"my b = ({v: \\z -> \"k\"}).v (x)",⟨"a.yu",13,497,526⟩⟩
def field : FieldLit := ⟨"v","z","k"⟩
def terms : CallParts655 := ⟨"b",field.emit,"v","x"⟩
def terminal : UpperTerminal655 := slots655 finalBlock terms (.field field)
def pickBlock (i : Nat) : Block := blocks[i]?.getD finalBlock

def row : BoundRow655 :=
  boundRow655 terminal (pickBlock 10) (pickBlock 7) (pickBlock 9) "x" "A" "f" "f" "r"
    (.operation "E" "o") (some (pickBlock 8,"E","o"))

def chosen : MemberChoice655 := .field (literalMember655 terminal field) (literalBody655 terminal field)

def site (r lo hi : Nat) : FileSite := ⟨"a.yu",r,lo,hi⟩

def roster : LoadedMethods := ⟨[
  ⟨⟨"L",site 1 17 18⟩,1,⟨"l",site 1 48 49⟩,true⟩,
  ⟨⟨"R",site 2 86 87⟩,1,⟨"r",site 2 117 118⟩,true⟩,
  ⟨⟨"P",site 3 155 156⟩,1,⟨"p",site 3 193 194⟩,false⟩],
  [⟨⟨"L",site 4 210 211⟩,1,[]⟩,
   ⟨⟨"R",site 5 220 221⟩,1,[]⟩,
   ⟨⟨"P",site 6 230 231⟩,1,[⟨"p",site 6 340 341⟩]⟩]⟩

def st : UpperStatic655 := ⟨terminal,roster,[]⟩
def stub : WrittenReleaseStub := ⟨src.recursion,src.producer,site 11 455 476⟩
def lex : List KeptDecl :=
  [⟨pickBlock 0,d0⟩,⟨pickBlock 1,d1⟩,⟨pickBlock 2,d2⟩,⟨pickBlock 3,d3⟩,
   ⟨pickBlock 4,d4⟩,⟨pickBlock 5,d5⟩,⟨pickBlock 6,d6⟩]

end C656UpperComponents
