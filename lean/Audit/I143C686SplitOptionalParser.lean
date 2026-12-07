import Yulang.I143SplitOptionalParser686
import Audit.I143C686SplitParser

namespace Yulang.I143.C686.SplitOptionalAudit
open C682 C683 LayoutAudit C684 SplitParserAudit
open C680.FreeAxisFamily (ar)
open UniversalAudit (unstable)

def fresh := noRequired
def optionalBase : Actual.Response := .inter (.record 3 a OpenAudit.mix) (.record 5 b OpenAudit.mix)
def known : Actual.Response := .recordDefault 1 optionalBase .bottom
def both : Actual.Response := .recordDefault 8 (.recordDefault 1 known unstable) unstable
def belowWrong : Actual.Response := .recordDefault 1 optionalBase b
def pending : Actual.Response := .recordDefault 1 optionalBase unstable
def anchored : Actual.Response := ar a (ar b both)

def test (p : Actual.Response) : Bool × Bool × Bool × Bool × Nat :=
  let i := actual p
  ((SplitOptionalParser.scan p).isSome,(SplitOpenParser.run i).residual.isSome,SplitOptionalParser.check i,
    (SplitOptionalParser.run i).residual.isSome,(SplitOptionalParser.run i).alternatives.length)


#guard [fresh,known,both].all (fun p => test p == (true,true,true,false,1))
#guard test anchored == (false,true,true,false,1)
#guard [belowWrong,pending,unsigned].all (fun p => test p == (false,true,false,true,0))

def freshResult := SplitOptionalParser.scan fresh
def knownResult := SplitOptionalParser.scan known
theorem fresh_known : freshResult.isSome = true := by cbv
theorem typed_known : knownResult.isSome = true := by cbv

theorem checks_not_defaults :
    (((freshResult.get fresh_known).val.normal.required 8).term = .top) ∧
    (((knownResult.get typed_known).val.normal.required 1).term = .inter a a) := ⟨rfl,rfl⟩

theorem source_kept : (knownResult.get typed_known).val.code = known :=
  (knownResult.get typed_known).property

theorem readback (confirmed : SplitOptionalParser.check (actual anchored) = true)
    (out : CommonEffectRequestGeneration.Computation) (typed : Yulang.I142.C677.Declarative (actual anchored) out) :
    ∃ a ∈ (SplitOptionalParser.run (actual anchored)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  SplitOptionalParser.readback (actual anchored) confirmed out typed


end Yulang.I143.C686.SplitOptionalAudit

#print axioms Yulang.I143.C686.SplitOptional.mask_exact
#print axioms Yulang.I143.C686.SplitOptional.concrete_exact
#print axioms Yulang.I143.C686.SplitOptionalParser.addDefault
#print axioms Yulang.I143.C686.SplitOptionalParser.fill
#print axioms Yulang.I143.C686.SplitOptionalParser.scan
#print axioms Yulang.I143.C686.SplitOptionalParser.entry
#print axioms Yulang.I143.C686.SplitOptionalParser.settled
#print axioms Yulang.I143.C686.SplitOptionalParser.pending_exact
#print axioms Yulang.I143.C686.SplitOptionalAudit.checks_not_defaults
#print axioms Yulang.I143.C686.SplitOptionalAudit.source_kept
#print axioms Yulang.I143.C686.SplitOptionalAudit.readback
