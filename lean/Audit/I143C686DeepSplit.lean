import Yulang.I143DeepSplit686
import Audit.I143C686SplitOptionalParser

namespace Yulang.I143.C686.DeepSplitAudit
open C682 C683 LayoutAudit C684 SplitParserAudit
open C680.FreeAxisFamily (ar)
open UniversalAudit (unstable)
def other : Actual.Response :=
  .inter (.record 1 b OpenAudit.mix) (.union (.required 1 a) MixedAudit.closedSide)
def freshJoin : Actual.Response := .union overlap other
def freshMeet : Actual.Response := .inter overlap other
def inherit : Actual.Response := .recordDefault 1 freshJoin unstable
def pile : Actual.Response := .record 6 (.pair (.variant 87 inherit) a)
  (.recordDefault 7 (.inter freshMeet freshJoin) unstable)
def rooted : Actual.Response := ar a (ar b pile)
def impossibleCell : Actual.Response := .record 6 (.pair (.variant 87 unsigned) a) freshMeet

def test (p : Actual.Response) : Bool × Bool × Bool × Bool × Nat :=
  let i := actual p
  ((DeepSplit.scan p).record?.isSome,(SplitOptionalParser.run i).residual.isSome,DeepSplit.check i,
    (DeepSplit.run i).residual.isSome,(DeepSplit.run i).alternatives.length)


#guard [freshJoin,freshMeet,inherit,pile].all (fun p => test p == (true,true,true,false,1))
#guard test rooted == (false,true,true,false,1)
#guard [impossibleCell,unsigned].all (fun p => test p == (false,true,false,true,0))

def observed := (DeepSplit.scan inherit).record?
theorem observed_some : observed.isSome = true := by cbv
def layout := (observed.get observed_some).val.normal
theorem promotes_shared_payload :
    (layout.required 1).term = .union (.inter a b) (.inter b a) ∧
    (layout.optional 1).term = .union (.inter a b) (.inter b a) := ⟨rfl,rfl⟩
theorem source_kept : (observed.get observed_some).val.code = inherit :=
  (observed.get observed_some).property

theorem rooted_readback (confirmed : DeepSplit.check (actual rooted) = true)
    (out : CommonEffectRequestGeneration.Computation) (typed : Yulang.I142.C677.Declarative (actual rooted) out) :
    ∃ a ∈ (DeepSplit.run (actual rooted)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  DeepSplit.readback (actual rooted) confirmed out typed


end Yulang.I143.C686.DeepSplitAudit

#print axioms Yulang.I143.C686.SplitOpenAlgebra.meet_valid
#print axioms Yulang.I143.C686.SplitOpenAlgebra.join_valid
#print axioms Yulang.I143.C686.SplitOpenAlgebra.mask_meet
#print axioms Yulang.I143.C686.SplitOpenAlgebra.mask_join
#print axioms Yulang.I143.C686.SplitOpenAlgebra.merged_wellFormed
#print axioms Yulang.I143.C686.SplitOpenAlgebra.concrete_exact
#print axioms Yulang.I143.C686.SplitAlgebraPiece.tie
#print axioms Yulang.I143.C686.SplitAlgebraPiece.layout
#print axioms Yulang.I143.C686.SplitAlgebraPiece.layout_value
#print axioms Yulang.I143.C686.SplitAlgebraPiece.combine
#print axioms Yulang.I143.C686.DeepSplit.scan
#print axioms Yulang.I143.C686.DeepSplit.entry
#print axioms Yulang.I143.C686.DeepSplit.settled
#print axioms Yulang.I143.C686.DeepSplit.pending_exact
#print axioms Yulang.I143.C686.DeepSplitAudit.promotes_shared_payload
#print axioms Yulang.I143.C686.DeepSplitAudit.source_kept
#print axioms Yulang.I143.C686.DeepSplitAudit.rooted_readback
