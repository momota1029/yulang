import Yulang.I143CertifiedCellResume687
import Audit.I143C687MixedResume

namespace Yulang.I143.C687.TopAudit
open C682 C683 LayoutAudit C684 C686 SplitParserAudit
open C680.FreeAxisFamily (ar)
open UniversalAudit (unstable)
open MixedResumeAudit (dependent separateHead)

def ofResult (r : Actual.Response) : Actual.Response :=
  .inter left (.union (.required 1 (ar a r)) MixedAudit.closedSide)
def pair : Actual.Response := ofResult (.pair a b)
def tagged : Actual.Response := ofResult (.variant 64 (.pair b a))
def varyingArrow : Actual.Response := ofResult (ar b a)
def square : Actual.Response := ar b (.recordDefault 1 pair unstable)
def tripleNegative : Actual.Response := ofResult (ar a b)
def variantWins : Actual.Response := .variant 92 tagged

def test (p : Actual.Response) : Bool × Bool × Bool × Nat :=
  let i := actual p
  ((MixedResume.run i).residual.isSome,TopCellResume.check i,(TopCellResume.run i).residual.isSome,
    (TopCellResume.run i).alternatives.length)

#guard [dependent,pair,tagged,varyingArrow,square,variantWins].all (fun p => test p == (true,true,false,1))
#guard [separateHead,tripleNegative].all (fun p => test p == (true,false,true,0))

def dependentCell : Actual.Response := .inter a (ar a a)
def parsed := TopCellDecoder.direct dependentCell
theorem parsed_yes : parsed.isSome = true := by cbv
theorem kept_ast : (parsed.get parsed_yes).val.term = dependentCell := (parsed.get parsed_yes).property
theorem cut_uses_top_only_at_result :
    (parsed.get parsed_yes).val.pol true = .arrow .bottom .empty .top .empty := rfl

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)

theorem exact_on_check (body : Actual.Response) (admissible : (actual body).Admissible)
    (checked : TopCellResume.check (actual body) = true) (out : Computation) :
    Declarative (actual body) out ↔
      ∃ a ∈ (TopCellResume.run (actual body)).alternatives,
        ∃ (rows : a.RParameters) (values : a.VParameters),
          Common.CompEquivalent (a.instantiate rows values) out := by
  refine ⟨TopCellResume.readback (actual body) checked out,?_⟩
  rintro ⟨a,mem,rows,values,relabel⟩
  exact Preservation.handler_weakening 31 (nest body) _ _
    (TopCellResume.entry.sound _ admissible a mem rows values) relabel


end Yulang.I143.C687.TopAudit

#print axioms Yulang.I143.C687.TopDependentBound.transfer
#print axioms Yulang.I143.C687.TopDependentBound.bound
#print axioms Yulang.I143.C687.TopDependentBound.exact_upper
#print axioms Yulang.I143.C687.TopCellDecoder.lifted
#print axioms Yulang.I143.C687.TopCellDecoder.top_cut
#print axioms Yulang.I143.C687.TopCellDecoder.dominates
#print axioms Yulang.I143.C687.TopCellDecoder.piece
#print axioms Yulang.I143.C687.CertifiedColumns.combine
#print axioms Yulang.I143.C687.CertifiedCellResume.entry
#print axioms Yulang.I143.C687.CertifiedCellResume.settled
#print axioms Yulang.I143.C687.CertifiedCellResume.pending_exact
#print axioms Yulang.I143.C687.TopAudit.kept_ast
#print axioms Yulang.I143.C687.TopAudit.cut_uses_top_only_at_result
#print axioms Yulang.I143.C687.TopAudit.exact_on_check
