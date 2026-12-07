import Yulang.I143CapturedBatch689
import Audit.I143C689Packet

namespace Yulang.I143.C689.CapturedBatchAudit
open Yulang.I143.C687
open CapturedBatch
open CapturedBothComparison (rawFlip flip_present)
open C680.FreeAxisFamily (row)

def triple := [false,true,false]

theorem genuine_three_use_program (cap : Common.Row) :
    Yulang.I142.C677.Declarative (input triple) (witnessed cap triple) :=
  all_uses cap triple

theorem first_and_third_not_second (cap : Common.Row) (absent : ¬ cap rawFlip) :
    (CapturedBoth.runResult cap (row (key triple[0]))).2 rawFlip ∧
    ¬ (CapturedBoth.runResult cap (row (key triple[1]))).2 rawFlip ∧
    (CapturedBoth.runResult cap (row (key triple[2]))).2 rawFlip :=
  ⟨Or.inr flip_present,no_cross_site cap triple ⟨1,by decide⟩ rawFlip absent (by decide),Or.inr flip_present⟩

end Yulang.I143.C689.CapturedBatchAudit
#print axioms Yulang.I143.C689.CapturedBatch.tuple_typed
#print axioms Yulang.I143.C689.CapturedBatch.all_uses
#print axioms Yulang.I143.C689.CapturedBatch.actual_if_checked
#print axioms Yulang.I143.C689.CapturedBatch.capture_present
#print axioms Yulang.I143.C689.CapturedBatch.no_cross_site
#print axioms Yulang.I143.C689.CapturedBatchAudit.genuine_three_use_program
#print axioms Yulang.I143.C689.CapturedBatchAudit.first_and_third_not_second
