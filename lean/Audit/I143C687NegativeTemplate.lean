import Yulang.I143NegativeDecoder687
import Audit.I143C687Spine

namespace Yulang.I143.C687.NegativeAudit
open C682 C683 LayoutAudit C684 C686 SplitParserAudit
open C680.FreeAxisFamily (ar)
open UniversalAudit (unstable)

def shape (term : Actual.Response) : Actual.Response := .inter left (.union (.required 1 term) MixedAudit.closedSide)
def pair : Actual.Response := shape (.pair (ar a b) (ar a (.base .unit)))
def variant : Actual.Response := shape (.variant 0 (ar a b))
def record : Actual.Response := shape (.record 18 (ar a b) .exactEmpty)
def unions : Actual.Response := shape (.union (ar a b) (ar a (.base .bool)))
def buried : Actual.Response := shape (ar b (.pair (ar a b) (ar a (.base .unit))))
def named : Actual.Response := ar a (.recordDefault 1 pair unstable)
def compoundDomain : Actual.Response := shape (ar (.pair a b) .top)
def bothSigns : Actual.Response := shape (.pair a (ar a b))

def test (p : Actual.Response) : Bool × Bool × Bool × Nat :=
  let i := actual p
  ((LiteralCallReject.run i).residual.isSome,NegativeResume.check i,(NegativeResume.run i).residual.isSome,
    (NegativeResume.run i).alternatives.length)

#guard [pair,variant,record,named].all (fun p => test p == (true,true,false,1))
#guard [unions,buried,compoundDomain,bothSigns].all (fun p => test p == (true,false,true,0))

def variantCell : Actual.Response := .inter a (.variant 0 (ar a b))
def parsed := NegativeDecoder.direct variantCell
theorem parsed_yes : parsed.isSome = true := by cbv
theorem old_syntax : (parsed.get parsed_yes).val.term = variantCell :=
  (parsed.get parsed_yes).property

theorem variant_upper :
    (parsed.get parsed_yes).val.pol true = .variant 0 (.arrow .bottom .empty .top .empty) := rfl

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)

theorem covers_checked (authored : Actual.Response) (admissible : (actual authored).Admissible)
    (checked : NegativeResume.check (actual authored) = true) (out : Computation) :
    Declarative (actual authored) out ↔
      ∃ a ∈ (NegativeResume.run (actual authored)).alternatives,
        ∃ (rows : a.RParameters) (values : a.VParameters),
          Common.CompEquivalent (a.instantiate rows values) out := by
  refine ⟨NegativeResume.readback (actual authored) checked out,?_⟩
  rintro ⟨a,mem,rows,values,relabel⟩
  exact Preservation.handler_weakening 31 (nest authored) _ _
    (NegativeResume.entry.sound _ admissible a mem rows values) relabel


end Yulang.I143.C687.NegativeAudit

#print axioms Yulang.I143.C687.NegativeTemplate.view_exact
#print axioms Yulang.I143.C687.NegativeTemplate.antitone
#print axioms Yulang.I143.C687.NegativeTemplate.slot_read
#print axioms Yulang.I143.C687.NegativeTransfer.fresh_no_root
#print axioms Yulang.I143.C687.NegativeTransfer.transfer
#print axioms Yulang.I143.C687.NegativeTransfer.exact
#print axioms Yulang.I143.C687.NegativeTransfer.envelope
#print axioms Yulang.I143.C687.NegativeDecoder.scan
#print axioms Yulang.I143.C687.NegativeDecoder.substituting
#print axioms Yulang.I143.C687.NegativeDecoder.piece
#print axioms Yulang.I143.C687.NegativeResume.entry
#print axioms Yulang.I143.C687.NegativeAudit.old_syntax
#print axioms Yulang.I143.C687.NegativeAudit.variant_upper
#print axioms Yulang.I143.C687.NegativeAudit.covers_checked
