import Yulang.I144EntryC690
import Yulang.I143CapturedBatch689
import Yulang.I143StripModels689
import Yulang.I143MinimalUnionCounterexample689

/-! AST controls of fragment membership. Their presence does not imply
the solver has complete coverage. The union-bearing declaration is an
internal Lean fixture, not an authored union annotation. -/
namespace Yulang.I144.C690.Controls
open Yulang.I144.C690.Fragment (Program)
open Yulang.I142.C677 (Input)
open CommonEffectRequestGeneration (Declaration)
open Yulang.I143.C689
open Yulang.I143.C688
open Yulang.I143.C687

def echoDecl : Declaration Empty := ⟨1,31,[],.var (.inr 0),.var (.inr 0)⟩
def echo : Input 1 := ⟨[echoDecl],[],.handler .all 0
  (.request 0 (.lit .bool)) (.var 0) (.app (.var 1) (.var 0))⟩
def echoBad : Input 1 := ⟨[echoDecl],[],.handler .all 0
  (.request 0 (.lit .bool)) (.var 0) (.app (.lit .int) (.var 0))⟩

def send : SymbolicEntry.Input 1 := ⟨[⟨71,0⟩],SymbolicEntry.author ⟨0,0⟩⟩
def both : Input 1 := CapturedBatch.input [false,true]
def one : Input 1 := ⟨[],[],.lam (.lit .int)⟩

def strip : Input 1 :=
  StripModels.strip [FixedSend.operation 17 (.base .bool)] [⟨.base .int,[17]⟩] 0 (.var 0)
def strip2 : Input 1 :=
  StripModels.strip2 [FixedSend.operation 17 (.base .bool)] [⟨.base .int,[17]⟩] 0 (.var 0)
def field : Input 1 := ⟨[],[],.field 7 (.record 7 (.lit .bool) (.record 8 (.lit .int) .emptyRecord))⟩
def branchPair : Input 1 := ⟨[],[],.branch (.lit .bool)
  (.fst (.pair (.lit .int) (.lit .bool))) (.snd (.pair (.lit .unit) (.lit .int)))⟩

def unionFixture : Input 1 := MinimalUnionCounterexample.input
def ordinaryFixture : Input 1 := MinimalUnionCounterexample.control

def ground (i : Input 1) : Program 1 1 := .ground i
def family : Program 1 1 := .family send
def familyPair : Program 1 1 := .family ⟨send.table,.pair send.ast send.ast⟩
def familyUnit : Program 1 1 := .family ⟨send.table,.lit .unit⟩

def observation (i : Program 1 1) : Bool × String × Nat :=
  (Fragment.test i,(EntryPoint.run i).label,(EntryPoint.run i).results.length)

end Yulang.I144.C690.Controls
