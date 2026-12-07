import Yulang.I143ClosedCompare685

namespace Yulang.I143.C685.ClosedAudit
open ClosedDepth (Code)

def fn (a b : Code) : Code := .arrow a .empty b .empty
def broad : Code := fn .top .bottom
def narrow : Code := fn .bottom .bottom
def anyResult : Code := fn .top .top
def shapeOnly : Code := fn (.union (.base .bool) (fn .bottom .top)) .bottom
def usingDefault : Code :=
  fn (.union (.recordDefault 9 (.record 7 .bottom .exactEmpty) (.base .bool))
    (fn .bottom .top)) (.inter .top .bottom)
def meets : Code := .inter broad narrow
def joins : Code := .union broad narrow
def unrelated : Code := .base .unit
def mismatched : Code := fn (.union (.base .bool) (.base .unit)) .bottom

theorem broad_yes : ClosedCompare.check broad = true := rfl
theorem narrow_no : ClosedCompare.check narrow = false := rfl
theorem result_no : ClosedCompare.check anyResult = false := rfl
theorem mixed_shape_yes : ClosedCompare.check shapeOnly = true := rfl
theorem default_yes : ClosedCompare.check usingDefault = true := rfl
theorem meet_yes : ClosedCompare.check meets = true := rfl
theorem union_no : ClosedCompare.check joins = false := rfl
theorem unrelated_no : ClosedCompare.check unrelated = false := rfl
theorem only_nonarrow_no : ClosedCompare.check mismatched = false := rfl

end Yulang.I143.C685.ClosedAudit

open Yulang.I143.C685
#print axioms HeadDecision.eval_mono
#print axioms HeadDecision.role
#print axioms HeadDecision.shape
#print axioms HeadDecision.role_needs_arrow
#print axioms HeadDecision.ordinary_requires
#print axioms HeadDecision.arrow_requires
#print axioms EmptyDomainDecision.exact
#print axioms EmptyDomainDecision.branch_exact
#print axioms DeliverDecision.delivers_iff
#print axioms DeliverDecision.shell
#print axioms DeliverDecision.snapshot_exact
#print axioms ClosedDepth.stable
#print axioms ClosedCompare.exact_lower
#print axioms ClosedCompare.exact_original
#print axioms ClosedAudit.broad_yes
#print axioms ClosedAudit.narrow_no
#print axioms ClosedAudit.result_no
#print axioms ClosedAudit.mixed_shape_yes
#print axioms ClosedAudit.default_yes
#print axioms ClosedAudit.meet_yes
#print axioms ClosedAudit.union_no
#print axioms ClosedAudit.unrelated_no
#print axioms ClosedAudit.only_nonarrow_no
