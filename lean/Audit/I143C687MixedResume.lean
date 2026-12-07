import Yulang.I143MixedResume687
import Audit.I143C686MixedCell

namespace Yulang.I143.C687.MixedResumeAudit
open C682 C683 LayoutAudit C684 C686 SplitParserAudit
open C680.FreeAxisFamily (ar)
open UniversalAudit (unstable)

def reversed : Actual.Response := .inter (.union (.required 1 (ar a b)) MixedAudit.closedSide) left
def wrapped : Actual.Response := ar a (.recordDefault 1 unsigned unstable)
def nested : Actual.Response := .record 7 (.variant 82 unsigned) unsigned
def dependent : Actual.Response := .inter left (.union (.required 1 (ar a a)) MixedAudit.closedSide)
def separateHead : Actual.Response := .inter left (.union (.required 1 (ar b b)) MixedAudit.closedSide)

def test (p : Actual.Response) : Bool × Bool × Bool × Nat :=
  let i := actual p
  ((DeepSplit.run i).residual.isSome,MixedResume.check i,(MixedResume.run i).residual.isSome,
    (MixedResume.run i).alternatives.length)

#guard [unsigned,reversed,wrapped,nested].all (fun p => test p == (true,true,false,1))
#guard [dependent,separateHead].all (fun p => test p == (true,false,true,0))

def parsed := (MixedResume.scan unsigned).record?
theorem parsed_some : parsed.isSome = true := by cbv
def layout := (parsed.get parsed_some).val.normal

theorem unchanged_source : (parsed.get parsed_some).val.code = unsigned :=
  (parsed.get parsed_some).property

theorem correlated_cells :
    (layout.required 1).term = a ∧ (layout.optional 1).term = .inter a (ar a b) ∧
      (layout.optional 1).pol true = .arrow .bottom .empty .top .empty := ⟨rfl,rfl,rfl⟩

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)

theorem exact_on_check (body : Actual.Response) (admissible : (actual body).Admissible) (checked : MixedResume.check (actual body) = true)
    (out : Computation) :
    Declarative (actual body) out ↔
      ∃ a ∈ (MixedResume.run (actual body)).alternatives,
        ∃ (rows : a.RParameters) (values : a.VParameters),
          Common.CompEquivalent (a.instantiate rows values) out := by
  refine ⟨MixedResume.readback (actual body) checked out,?_⟩
  rintro ⟨a,mem,rows,values,relabel⟩
  exact Preservation.handler_weakening 31 (nest body) _ _
    (MixedResume.entry.sound _ admissible a mem rows values) relabel


end Yulang.I143.C687.MixedResumeAudit

#print axioms Yulang.I143.C687.IndependentResult.transfer_arrow
#print axioms Yulang.I143.C687.IndependentResult.bound
#print axioms Yulang.I143.C687.IndependentResult.exact_hi
#print axioms Yulang.I143.C687.MixedCellDecoder.stable
#print axioms Yulang.I143.C687.MixedCellDecoder.piece
#print axioms Yulang.I143.C687.MixedCellDecoder.decode
#print axioms Yulang.I143.C687.MixedColumns.certify
#print axioms Yulang.I143.C687.MixedColumns.combine
#print axioms Yulang.I143.C687.MixedResume.entry
#print axioms Yulang.I143.C687.MixedResume.readback
#print axioms Yulang.I143.C687.MixedResume.settled
#print axioms Yulang.I143.C687.MixedResume.pending_exact
#print axioms Yulang.I143.C687.MixedResumeAudit.unchanged_source
#print axioms Yulang.I143.C687.MixedResumeAudit.correlated_cells
#print axioms Yulang.I143.C687.MixedResumeAudit.exact_on_check
