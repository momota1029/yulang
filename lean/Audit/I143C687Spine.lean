import Yulang.I143RepeatedSpineDecoder687
import Audit.I143C687TopDependent

namespace Yulang.I143.C687.SpineAudit
open C682 C683 LayoutAudit C684 C686 SplitParserAudit
open C680.FreeAxisFamily (ar)
open UniversalAudit (unstable)

def independent := TopAudit.tripleNegative
def positive : Actual.Response := TopAudit.ofResult (ar a (ar a (.pair a b)))
def rightSide : Actual.Response := .inter (.union (.required 1 (ar a (ar a b))) MixedAudit.closedSide) left
def nested : Actual.Response := .recordDefault 1 (.record 9 (.pair a b) positive) unstable
def anchored : Actual.Response := ar b nested
def dependentNegative : Actual.Response := TopAudit.ofResult (ar a (.pair (ar a b) a))
def switchedSlot : Actual.Response := MixedResumeAudit.separateHead

def test (p : Actual.Response) : Bool × Bool × Bool × Nat :=
  let i := actual p
  ((TopCellResume.run i).residual.isSome,SpineResume.check i,(SpineResume.run i).residual.isSome,
    (SpineResume.run i).alternatives.length)


#guard [independent,positive,rightSide,nested,anchored].all (fun p => test p == (true,true,false,1))
#guard [dependentNegative,switchedSlot].all (fun p => test p == (true,false,true,0))

def authoredCell : Actual.Response := .inter a (ar a (ar a b))
def scanned := RepeatedSpineDecoder.direct authoredCell
theorem scanned_yes : scanned.isSome = true := by cbv
theorem source_fixed : (scanned.get scanned_yes).val.term = authoredCell :=
  (scanned.get scanned_yes).property
theorem retains_two_arrows :
    (scanned.get scanned_yes).val.pol true =
      .arrow .bottom .empty (.arrow .bottom .empty .top .empty) .empty := rfl

def frame : RepeatedSpine.Frame := (Common.rowEmpty,Common.rowEmpty)
theorem live_at_two :
    RepeatedSpine.site [frame,frame] 2 (.arrowResult (.arrowArgument 9)) = some (9,0) ∧
      RepeatedSpine.site [frame,frame] 1 (.arrowResult (.arrowArgument 9)) = none :=
  ⟨rfl,rfl⟩

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)

theorem exact_on_check (body : Actual.Response) (admissible : (actual body).Admissible)
    (checked : SpineResume.check (actual body) = true) (out : Computation) :
    Declarative (actual body) out ↔
      ∃ a ∈ (SpineResume.run (actual body)).alternatives,
        ∃ (rows : a.RParameters) (values : a.VParameters),
          Common.CompEquivalent (a.instantiate rows values) out := by
  refine ⟨SpineResume.readback (actual body) checked out,?_⟩
  rintro ⟨a,mem,rows,values,relabel⟩
  exact Preservation.handler_weakening 31 (nest body) _ _
    (SpineResume.entry.sound _ admissible a mem rows values) relabel


end Yulang.I143.C687.SpineAudit

#print axioms Yulang.I143.C687.RepeatedSpine.at_site
#print axioms Yulang.I143.C687.RepeatedSpine.away_site
#print axioms Yulang.I143.C687.RepeatedSpine.selected_fresh
#print axioms Yulang.I143.C687.RepeatedSpine.transfer
#print axioms Yulang.I143.C687.RepeatedSpine.exact_high
#print axioms Yulang.I143.C687.SpineEnvelope.transfer_chain
#print axioms Yulang.I143.C687.SpineEnvelope.bound
#print axioms Yulang.I143.C687.RepeatedSpineDecoder.extract
#print axioms Yulang.I143.C687.RepeatedSpineDecoder.piece
#print axioms Yulang.I143.C687.SpineResume.entry
#print axioms Yulang.I143.C687.SpineAudit.source_fixed
#print axioms Yulang.I143.C687.SpineAudit.retains_two_arrows
#print axioms Yulang.I143.C687.SpineAudit.live_at_two
#print axioms Yulang.I143.C687.SpineAudit.exact_on_check
