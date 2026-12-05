import OrdinaryBytes

open C656OrdinaryData C656OrdinaryBytes
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C656OrdinaryArgument

set_option maxRecDepth 30000
set_option maxHeartbeats 90000000
set_option cbv.maxSteps 19000000
attribute [local cbv_eval] String.contains_char_eq

def blockAt (i : Nat) : Block := entryBlocks[i]?.getD ⟨"",⟨"",0,0,0⟩⟩

def callBlock : Block := ⟨"my b = ({n: j a}).v (x)",⟨"e.yu",15,543,566⟩⟩
def writtenCall : RowCall := ⟨"b",.record "n" "j" "a","v","x"⟩
def callbackBody : BodyRow := .operation "E" "o"

def op : Option (Located (String × String)) := some (blockAt 10,"E","o")
def actualArgument : ArgumentRead :=
  packet callBlock (blockAt 12) (blockAt 9) (blockAt 11) writtenCall "x" "A" "f" "f" "r" callbackBody op

def hBlock : Block := childBlocks.head?.getD ⟨"",⟨"",0,0,0⟩⟩
def hText : String := "our impl V ({n: 'a}) (A 'r):"
def hHead : RowHead := ⟨.band,"V",.record "n" (.var "a"),"A","r"⟩
def actualHead : HeadRead := packetHead hBlock hText hHead
def input : InputRead := ⟨actualArgument,[actualHead]⟩


end C656OrdinaryArgument
