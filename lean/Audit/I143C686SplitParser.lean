import Yulang.I143SplitOpenParser686
import Audit.I143C686Join

namespace Yulang.I143.C686.SplitParserAudit
open C682 C683 LayoutAudit C684
open C680.FreeAxisFamily (ar)
open UniversalAudit (unstable)

def left : Actual.Response := .record 1 a OpenAudit.mix
def right : Actual.Response := .union (.required 1 b) MixedAudit.closedSide
def overlap : Actual.Response := .inter left right
def selected : Actual.Response := .recordDefault 1 overlap unstable
def afterInstall : Actual.Response := .recordDefault 9 (.record 9 (.pair b a) selected) unstable
def underArrow : Actual.Response := ar a (ar b afterInstall)
def boxed : Actual.Response := .variant 95 selected
def noRequired : Actual.Response := .recordDefault 8 overlap unstable
def unsigned : Actual.Response :=
  .inter left (.union (.required 1 (ar a b)) MixedAudit.closedSide)

def test (p : Actual.Response) : Bool × Bool × Bool × Bool × Nat :=
  let i := actual p
  ((SplitOpenParser.scan p).isSome,(JoinParser.run i).residual.isSome,SplitOpenParser.check i,
    (SplitOpenParser.run i).residual.isSome,(SplitOpenParser.run i).alternatives.length)


#guard [overlap,selected,afterInstall].all (fun p => test p == (true,true,true,false,1))
#guard [underArrow,boxed].all (fun p => test p == (false,true,true,false,1))
#guard [noRequired,unsigned].all (fun p => test p == (false,true,false,true,0))

def old := SplitOpenParser.scan overlap
def promoted := SplitOpenParser.scan selected
theorem old_exists : old.isSome = true := by cbv
theorem promoted_exists : promoted.isSome = true := by cbv
def before := (old.get old_exists).val.normal
def after := (promoted.get promoted_exists).val.normal

theorem separate_cells :
    (before.required 1).term = a ∧ (before.optional 1).term = .inter a b ∧
    (after.required 1).term = .inter a b ∧ (after.optional 1).term = .inter a b := ⟨rfl,rfl,rfl,rfl⟩

theorem authored_source : (promoted.get promoted_exists).val.code = selected :=
  (promoted.get promoted_exists).property

theorem unsupported_typed : Yulang.I142.C677.Declarative (actual unsigned) (.top,Common.rowEmpty) :=
  declarative_top unsigned

theorem readback (confirmed : SplitOpenParser.check (actual underArrow) = true)
    (out : CommonEffectRequestGeneration.Computation) (typed : Yulang.I142.C677.Declarative (actual underArrow) out) :
    ∃ a ∈ (SplitOpenParser.run (actual underArrow)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  SplitOpenParser.readback (actual underArrow) confirmed out typed


end Yulang.I143.C686.SplitParserAudit

#print axioms Yulang.I143.C686.SplitOpenCompare.target
#print axioms Yulang.I143.C686.SplitOpenCompare.source
#print axioms Yulang.I143.C686.SplitOpenEnvelope.lower_dom
#print axioms Yulang.I143.C686.SplitOpenEnvelope.upper_dom
#print axioms Yulang.I143.C686.SplitOpenEnvelope.envelope
#print axioms Yulang.I143.C686.SplitOpenPiece.typed_dominance
#print axioms Yulang.I143.C686.SplitOpenPiece.certify
#print axioms Yulang.I143.C686.SplitOpenPiece.correct
#print axioms Yulang.I143.C686.SplitOpenPiece.merge
#print axioms Yulang.I143.C686.SplitOpenPush.mask_exact
#print axioms Yulang.I143.C686.SplitOpenPush.concrete_exact
#print axioms Yulang.I143.C686.SplitOpenParser.pushed
#print axioms Yulang.I143.C686.SplitOpenParser.promote
#print axioms Yulang.I143.C686.SplitOpenParser.entry
#print axioms Yulang.I143.C686.SplitOpenParser.settled
#print axioms Yulang.I143.C686.SplitOpenParser.pending_exact
#print axioms Yulang.I143.C686.SplitParserAudit.separate_cells
#print axioms Yulang.I143.C686.SplitParserAudit.authored_source
#print axioms Yulang.I143.C686.SplitParserAudit.unsupported_typed
#print axioms Yulang.I143.C686.SplitParserAudit.readback
