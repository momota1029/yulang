import Yulang.I146ScalarProfileReadbackC700

/-! The actual guarded higher-order runner visits one authored
polymorphic capture use. Its fresh result slot and the untouched
earlier obligations are computed, not assumed by a readback input. -/
namespace Yulang.I146.C700.Batch

open Core.PresenceGeneration (TyTerm RowTerm CompTerm)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Build Call base)
open Yulang.I146.C698.Shared.Assembly.Ground (Code data)
open Yulang.I146.C699.Local (closeWithValue)
open Yulang.I146.C699.Local.Higher (Val State)
open Yulang.I146.C699.Local.Monomorphic.Run (evaluate reify)
open Yulang.I143.C687.CapturedBoth (declaration flip other runAST useAST)
open Yulang.I143.C689.CapturedBatch (index key)

def signatures := [declaration flip,declaration other]
def rootName : Name (Port 1) := .param .argument
def nslot (j : Nat) : Name (Port 1) := .param (.site j)
def unitCode : Code 1 := .pure (.base .unit)

def savedBody : Resolved 1 := .pair (.app (.var 1) (.lit .unit)) (.app (.var 0) (.lit .unit))

def captured : List (Val 1 1) := [.closure 0 savedBody [.code (.var rootName)],.code (.var rootName)]

def before (slot serial : Nat) (past : List (Call 1)) (needsSaved : Bool) : State 1 :=
  ⟨⟨slot,past,[]⟩,serial+1,(if needsSaved then [0] else []),[],[]⟩

def callAt (j : Nat) : Call 1 := ⟨unitCode,j+1⟩

def useCode (b : Bool) (slot : Nat) : Code 1 :=
  .pure (.arrow (.var (nslot slot)) (.var (nslot slot))
    (.pair (.var (nslot (slot+1))) (.base .unit))
    (.join (.join (.var rootName) (.var (nslot (slot+1)))) (.join (.var (.operation (key b))) .empty)))

def oneUse (fuel : Nat) (b : Bool) (st : State 1) : Option (Code 1 × State 1) := do
  let (v,k) ← evaluate signatures closeWithValue fuel captured (useAST (index b)) st
  reify signatures closeWithValue fuel v k

def useBody (b : Bool) (slot : Nat) : Code 1 :=
  ⟨.pair (.var (nslot (slot+1))) (.base .unit),
    .join (.join (.var rootName) (.var (nslot (slot+1)))) (.join (.var (.operation (key b))) .empty)⟩

def openedState (slot serial : Nat) (past : List (Call 1)) (needsSaved : Bool) : State 1 :=
  let stage : State 1 := ⟨⟨slot+2,past ++ [callAt slot],[]⟩,serial+3,
    (serial+2)::(serial+1)::(if needsSaved then [0] else []),[slot],[]⟩
  (stage.discharge (serial+2)).discharge 0

set_option maxHeartbeats 8000000

theorem guarded_use_before_close (extra slot serial : Nat) (past : List (Call 1)) (needsSaved b : Bool) :
    oneUse (extra+12) b (before slot serial past needsSaved) =
      Yulang.I146.C699.Local.Higher.closeFormal closeWithValue slot (serial+1)
        (useBody b slot) (openedState slot serial past needsSaved) := by
  cases b <;> rfl

theorem guarded_use_updates_once (extra slot serial : Nat) (past : List (Call 1)) (needsSaved b : Bool)
    (safe : Yulang.I146.C699.Local.noDemandMentions slot (past ++ [callAt slot]) = true) :
    oneUse (extra+12) b (before slot serial past needsSaved) =
      some (useCode b slot,before (slot+2) (serial+2) (past ++ [callAt slot]) false) := by
  rw [guarded_use_before_close]
  cases needsSaved <;> simp [Yulang.I146.C699.Local.Higher.closeFormal,openedState,
    Yulang.I146.C699.Local.Higher.State.discharge,Yulang.I146.C699.Local.owned,Yulang.I146.C699.Local.withheld,
    closeWithValue,Yulang.I146.C699.Local.localArrow,before,useCode,useBody,nslot,safe]

end Yulang.I146.C700.Batch
