import NegativeFiles
import OrdinaryElection

open C656OrdinaryData C656OrdinaryArgument
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open I133

namespace C657
set_option maxRecDepth 39000
set_option maxHeartbeats 90000000
set_option cbv.maxSteps 19000000
attribute [local cbv_eval] String.contains_char_eq

def hidText := "my impl V ({n: 'a}) (A 'r):"
def pubText := "pub impl V ({n: 'a}) (A 'r):"
def hidHead : HeadRead :=
  packetHead hidBlock hidText {hHead with visibility := .privateChild}
def ourHead (row offset : Nat) : HeadRead :=
  packetHead (ourAt row offset) hText hHead
def pubHead (row offset : Nat) : HeadRead :=
  packetHead (pubAt row offset) pubText {hHead with visibility := .publicChild}
def heads : Side → List HeadRead
  | .hidden => [hidHead]
  | .ourPub => [ourHead 0 0,pubHead 1 49]
  | .pubOur => [pubHead 0 0,ourHead 1 49]

def mAt (row offset : Nat) (hidden : Bool := false) : ImplMethods :=
  let shift := if hidden then 8 else 9
  let m := if hidden then 38 else 39
  ⟨⟨"V",⟨"h.yu",row,offset+shift,offset+shift+1⟩⟩,2,
    [⟨"v",⟨"h.yu",row,offset+m,offset+m+1⟩⟩]⟩
def childMethods : Side → List ImplMethods
  | .hidden => [mAt 0 0 true]
  | .ourPub | .pubOur => [mAt 0 0 false,mAt 1 49 false]
def methods (s : Side) : LoadedMethods :=
  ⟨C656OrdinaryStatic.methods.roles, C656OrdinaryStatic.methods.impls.take 3 ++ childMethods s⟩
def inp (s : Side) : InputRead := ⟨actualArgument,heads s⟩

theorem read_hid : readHead (file .hidden) hidBlock = some hidHead := by cbv
theorem read_our0 : readHead (file .ourPub) (ourAt 0 0) = some (ourHead 0 0) := by cbv
theorem read_pub1 : readHead (file .ourPub) (pubAt 1 49) = some (pubHead 1 49) := by cbv
theorem read_pub0 : readHead (file .pubOur) (pubAt 0 0) = some (pubHead 0 0) := by cbv
theorem read_our1 : readHead (file .pubOur) (ourAt 1 49) = some (ourHead 1 49) := by cbv


end C657
