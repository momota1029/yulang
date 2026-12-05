import Yulang.GeneralDeclarativeI65I74SurfaceA2I134DelayAgreement655

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C656ProducePacket

def d0 : Decl629 := .enum "e" "t"
def d1 : Decl629 := .role ⟨"L",[("a",some "e")],"l","str",some ("l",.string "")⟩
def d2 : Decl629 := .role ⟨"R",[("b",some "e")],"r","str",some ("r",.string "")⟩
def d3 : Decl629 := .role ⟨"P",[("n",none),("w",none)],"p","n",none⟩
def d4 : Decl629 := .impl ⟨"L",.named "e",[],[],none⟩
def d5 : Decl629 := .impl ⟨"R",.named "e",[],[],none⟩
def d6 : Decl629 := .impl ⟨"P",.listVar "a",[
  ⟨"a","L",some ("a",.outVar "z")⟩,⟨"a","R",some ("b",.named "e")⟩],
  [("n",.ordinary (.outVar "z")),("w",.project "a" "a")],some ("p",.ctor "e" "t")⟩

def src : Source := ⟨[d0,d1,d2,d3,d4,d5,d6],
  ⟨"j","k","e","n","j","k"⟩,⟨"a",.singleton "e" "t","p"⟩,⟨"b","j","x","v"⟩⟩

def pick : ProjectionAt := ⟨6,1,"w","a","a"⟩

set_option maxRecDepth 36000
set_option cbv.maxSteps 16000000
set_option maxHeartbeats 90000000
attribute [local cbv_eval] String.contains_char_eq

theorem chosen_projection : projectionAt src = some pick := by
  cbv

def seesWrittenRoot (g : GroundRelease) : Bool :=
  g.base.root == 6 && g.base.complete && checkProducerAnnotation655 src g

theorem producer_completes : (produce src pick).any seesWrittenRoot = true := by
  cbv

theorem producer_exists : ∃ g, produce src pick = some g ∧ g.base.root = pick.owner ∧
    checkProducerAnnotation655 src g = true := by
  cases h : produce src pick with
  | none =>
    have impossible := producer_completes
    simp [h] at impossible
  | some g =>
    have completion := producer_completes
    rw [h] at completion
    have good : g.base.root = 6 ∧ g.base.complete = true ∧
        checkProducerAnnotation655 src g = true := by
      simpa [seesWrittenRoot,and_assoc] using completion
    exact ⟨g,rfl,good.1,good.2.2⟩

#print axioms chosen_projection
#print axioms producer_exists

end C656ProducePacket
