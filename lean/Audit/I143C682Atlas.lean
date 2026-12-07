import Audit.I143C682Default

namespace Yulang.I143.C682.Atlas

open C680.FreeAxisFamily (ar localTy)
open Yulang.I142.C677 (Input)
open Yulang.Core.PresenceGeneration (TyTerm)

def rowKeys : List Nat := [0,1,31,300]
def axes : List (Fin 2) := [0,1]

def nest (a b c d : Actual.Response) : Actual.Response := ar (ar (ar a b) c) d

def forms (i j : Fin 2) : List Actual.Response :=
  let a := localTy i
  let b := localTy j
  [nest a b a b,
   ar (.variant 4 (.pair a b)) (.pair (ar b a) (.variant 7 a)),
   nest a a a (.required 2 (.pair a b)),
   nest a a a (.recordDefault 8 (.required 1 a) b),
   nest a a a (.recordDefault 8 (.record 1 a .emptyRecord) b),
   .pair (nest a a a (.variant 3 b)) (ar a b)]

def matrix : List (Nat × Fin 2 × Fin 2 × Nat × Input 1) :=
  rowKeys.flatMap fun key => axes.flatMap fun i => axes.flatMap fun j =>
    ((forms i j).zipIdx).map fun (response,n) => (key,i,j,n,Actual.input key response)

def success (x : Nat × Fin 2 × Fin 2 × Nat × Input 1) : Bool :=
  let y := DefaultResume.resume x.2.2.2.2
  y.alternatives.length == 1 && !y.residual.isSome

def negativeForms (i j : Fin 2) : List Actual.Response :=
  let a := localTy i
  let b := localTy j
  [nest a a a (.recordDefault 8 .exactEmpty b),
   nest a a a (.recordDefault 8 (.required 8 a) b)]

def negativeMatrix : List (Input 1) :=
  rowKeys.flatMap fun key => axes.flatMap fun i => axes.flatMap fun j =>
    (negativeForms i j).map (Actual.input key)

def stays (x : Input 1) : Bool :=
  let y := DefaultResume.resume x
  y.alternatives.isEmpty && y.residual.isSome

/-! These are runtime controls, not additional proofs of all model
claims; the individual certificates are audited separately. -/
#guard matrix.length == 96
#guard negativeMatrix.length == 32
set_option maxHeartbeats 0 in
#guard matrix.all success
set_option maxHeartbeats 0 in
#guard negativeMatrix.all stays
set_option maxHeartbeats 0 in
#eval (matrix.length, (matrix.filter success).length,negativeMatrix.length,(negativeMatrix.filter stays).length)

end Yulang.I143.C682.Atlas
