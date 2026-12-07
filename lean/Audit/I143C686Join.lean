import Yulang.I143JoinParser686
import Audit.I143C686RecursiveRecordChecked

namespace Yulang.I143.C686.JoinAudit
open C682 C683 LayoutAudit C684
open C680.FreeAxisFamily (ar)
open UniversalAudit (unstable)
def L : Actual.Response := .record 3 a (.record 4 a OpenAudit.mix)
def R : Actual.Response := .record 3 b (.record 5 b OpenAudit.mix)
def joined : Actual.Response := .union L R
def defaultShared : Actual.Response := .recordDefault 3 joined unstable
def defaultDrop : Actual.Response := .recordDefault 4 joined unstable
def nested : Actual.Response := .record 8 (.variant 88 defaultShared) defaultDrop
def anchored : Actual.Response := ar b (ar a nested)

def oppositesL : Actual.Response := .record 3 a OpenAudit.mix
def oppositesR : Actual.Response := .record 3 (ar a b) OpenAudit.mix
def needsOrientation : Actual.Response := .union oppositesL oppositesR
def needsFallback : Actual.Response := .recordDefault 1 joined unstable

def test (p : Actual.Response) : Bool × Bool × Bool × Bool × Nat :=
  let i := actual p
  ((JoinParser.scan p).record?.isSome,(RecursiveRecord.run i).residual.isSome,JoinParser.check i,
    (JoinParser.run i).residual.isSome,(JoinParser.run i).alternatives.length)


#guard [joined,defaultShared,defaultDrop,nested].all (fun p => test p == (true,true,true,false,1))
#guard test anchored == (false,true,true,false,1)
#guard [needsOrientation,needsFallback].all (fun p => test p == (false,true,false,true,0))

def parsed := (JoinParser.scan joined).record?
theorem parsed_yes : parsed.isSome = true := by cbv
def layout := (parsed.get parsed_yes).val.normal

theorem label_channels :
    layout.mandatory = [3] ∧ layout.constrained = [3,1] ∧ (layout.cells 3).term = .union a b :=
  ⟨rfl,rfl,rfl⟩

theorem source_unchanged : (parsed.get parsed_yes).val.code = joined := (parsed.get parsed_yes).property

theorem readback (confirmed : JoinParser.check (actual anchored) = true)
    (out : CommonEffectRequestGeneration.Computation)
    (typed : Yulang.I142.C677.Declarative (actual anchored) out) :
    ∃ a ∈ (JoinParser.run (actual anchored)).alternatives,
      ∃ (rows : a.RParameters) (values : a.VParameters),
        Common.CompEquivalent (a.instantiate rows values) out :=
  JoinParser.readback (actual anchored) confirmed out typed


end Yulang.I143.C686.JoinAudit

#print axioms Yulang.I143.C686.OpenJoin.common_sub
#print axioms Yulang.I143.C686.OpenJoin.surface_shape
#print axioms Yulang.I143.C686.OpenJoin.profile_payload
#print axioms Yulang.I143.C686.OpenJoin.mask_exact
#print axioms Yulang.I143.C686.OpenJoin.concrete_exact
#print axioms Yulang.I143.C686.OpenJoinPieces.columns
#print axioms Yulang.I143.C686.OpenJoinPieces.correct
#print axioms Yulang.I143.C686.OpenJoinPieces.merge
#print axioms Yulang.I143.C686.JoinParser.entry
#print axioms Yulang.I143.C686.JoinParser.settled
#print axioms Yulang.I143.C686.JoinParser.pending_exact
#print axioms Yulang.I143.C686.JoinAudit.label_channels
#print axioms Yulang.I143.C686.JoinAudit.source_unchanged
#print axioms Yulang.I143.C686.JoinAudit.readback
