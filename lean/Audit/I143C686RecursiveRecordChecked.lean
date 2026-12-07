import Yulang.I143RecursiveRecord686
import Audit.I143C686Required

namespace Yulang.I143.C686.RecursiveRecordAudit
open C682 C683 LayoutAudit C684 RequiredAudit
open UniversalAudit (unstable)
open C680.FreeAxisFamily (ar)

def innerRecord : Actual.Response := .record 7 (.pair a b) OpenAudit.mix
def liftNested : Actual.Response := .record 5 innerRecord OpenAudit.mix
def deepPair : Actual.Response := .record 5 (.pair (.variant 93 innerRecord) (.pair a innerRecord)) OpenAudit.mix
def repeated : Actual.Response := .recordDefault 5 (.recordDefault 5 deepPair unstable) unstable
def arrowWrapped : Actual.Response := ar b (ar a repeated)
def badNested : Actual.Response := .record 5 (.pair (.variant 93 badHead) (.pair a innerRecord)) OpenAudit.mix
def wrongOptional : Actual.Response := .recordDefault 1 liftNested unstable

def positives : List Actual.Response := [liftNested,deepPair,repeated,arrowWrapped]
def negatives : List Actual.Response := [badNested,wrongOptional]

def facts (p : Actual.Response) : Bool × Bool × Bool × Nat :=
  let i := actual p
  ((RequiredParser.run i).residual.isSome,RecursiveRecord.check i,
    (RecursiveRecord.run i).residual.isSome,(RecursiveRecord.run i).alternatives.length)


#guard positives.all (fun p => facts p == (true,true,false,1))
#guard negatives.all (fun p => facts p == (true,false,true,0))

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
theorem new_readback (checked : RecursiveRecord.check (actual arrowWrapped) = true)
    (out : Computation) (typed : Declarative (actual arrowWrapped) out) :
    ∃ a ∈ (RecursiveRecord.run (actual arrowWrapped)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  RecursiveRecord.readback (actual arrowWrapped) checked out typed

theorem typed_negative_control : Declarative (actual badNested) (.top,Common.rowEmpty) :=
  declarative_top badNested

end Yulang.I143.C686.RecursiveRecordAudit

#print axioms Yulang.I143.C686.RecursiveRecord.scan
#print axioms Yulang.I143.C686.RecursiveRecord.entry
#print axioms Yulang.I143.C686.RecursiveRecord.settled
#print axioms Yulang.I143.C686.RecursiveRecord.pending_exact
#print axioms Yulang.I143.C686.RecursiveRecordAudit.new_readback
#print axioms Yulang.I143.C686.RecursiveRecordAudit.typed_negative_control
