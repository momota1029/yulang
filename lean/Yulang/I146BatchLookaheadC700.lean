import Yulang.I146BatchStreamC700
namespace Yulang.I146.C700.Batch
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C699.Local.Higher (State Val)
open Yulang.I146.C699.Local (closeWithValue)
open Yulang.I146.C699.Local.Monomorphic.Run (evaluate reify)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I143.C687.CapturedBoth (runAST useAST)
open Yulang.I143.C689.CapturedBatch (tuple)
def capturedValue : Val 1 1 := .closure 0 savedBody [.code (.var rootName)]

def lookaheadCode : Code 1 :=
  .pure (.arrow (.inter (.arrow (.base .unit) .empty (.var (nslot 2)) (.var (nslot 2))) .top)
    (.var (nslot 0)) (.pair (.var (nslot 1)) (.var (nslot 2)))
    (.join (.join (.var rootName) (.var (nslot 1))) (.join (.var (nslot 0)) (.var (nslot 2)))))

def lookaheadState : State 1 := ⟨⟨3,[callAt 0],[]⟩,1,[],[],[]⟩

theorem open_saved_lookahead (fuel : Nat) :
    reify signatures closeWithValue (fuel+14) capturedValue (before 0 0 [] true) =
      some (lookaheadCode,lookaheadState) := rfl

def afterLookahead (fuel : Nat) : State 1 :=
  match reify signatures closeWithValue (fuel+14) capturedValue (before 0 0 [] true) with
  | some (_,changed) =>
    if Yulang.I146.C699.Local.Higher.onlyLocalProgress (before 0 0 [] true) changed then changed else before 0 0 [] true
  | none => before 0 0 [] true

theorem lookahead_does_not_consume_capture (fuel : Nat) : afterLookahead fuel = before 0 0 [] true := by
  unfold afterLookahead
  rw [open_saved_lookahead]
  rfl

end Yulang.I146.C700.Batch
