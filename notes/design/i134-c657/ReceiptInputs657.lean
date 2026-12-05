import PureArgument
import NegativeHeads

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C657Receipt
set_option maxRecDepth 32000
set_option maxHeartbeats 90000000
set_option cbv.maxSteps 19000000
attribute [local cbv_eval] String.contains_char_eq

def actual := C656OrdinaryArgument.actualHead
def activeArgument := C656OrdinaryArgument.actualArgument
def pureArgument := C657Pure.actualArgument
def activeReceipt := makeReceipt activeArgument actual
def pureReceipt := makeReceipt pureArgument actual
def active := C656OrdinaryData.bundle
def pureFiles := C657Pure.bundle
def call := C656OrdinaryData.q

private theorem read_input_known {files : List OriginalFile} {q : OriginalOccurrence}
    {r : ReadEntry} {a : ArgumentRead} {hs : List HeadRead}
    (entry : readEntry files q.path = some r) (arg : readArgument r q = some a)
    (heads : readLoadedHeads r a = hs) :
    readInput files q = some ⟨a,hs⟩ := by
  simp only [readInput,Option.bind_eq_bind,entry,arg,Option.bind_some,heads] <;> rfl

theorem read_active : readInput active call = some ⟨activeArgument,[actual]⟩ :=
  read_input_known C656OrdinaryLoader.exact_root C656OrdinaryArgument.exact_argument
    C656OrdinaryArgument.loaded_exact

theorem read_pure : readInput pureFiles call = some ⟨pureArgument,[actual]⟩ :=
  read_input_known C657Pure.exact_root C657Pure.exact_argument C656OrdinaryArgument.loaded_exact

theorem read_side (s : C657.Side) : readInput (C657.files s) call = some (C657.inp s) :=
  read_input_known (C657.variant_read s) (C657.variant_argument s) (C657.exact_roster s)

#print axioms read_active
#print axioms read_pure
#print axioms read_side
end C657Receipt
