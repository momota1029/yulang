import Yulang.I143RequiredParser686
import Audit.I143C685Structured

namespace Yulang.I143.C686.RequiredAudit
open C682 C683 LayoutAudit C684 C685
open UniversalAudit (unstable)
open C680.FreeAxisFamily (ar)
def joint : Actual.Response := .union (.required 1 a) (.record 1 b (.record 2 a .exactEmpty))
def required : Actual.Response := .recordDefault 1 joint unstable
def nested : Actual.Response := .recordDefault 1 (.recordDefault 7 joint unstable) unstable
def swapped : Actual.Response :=
  .recordDefault 1 (.union (.record 1 b (.record 2 a .exactEmpty)) (.required 1 a)) unstable
def addThenDefault : Actual.Response :=
  .recordDefault 1 (.record 1 (.pair b a) OpenAudit.mix) unstable
def addFresh : Actual.Response := .record 3 (.pair b a) OpenAudit.mix
def arrowWrapped : Actual.Response := ar a (ar b addThenDefault)
def insideVariant : Actual.Response := .variant 91 required

def aroundNew : Actual.Response := .variant 92 addThenDefault
def badHead : Actual.Response := .record 3 unstable OpenAudit.mix
def positives : List Actual.Response := [addThenDefault,addFresh,arrowWrapped,aroundNew]
def frozen : List Actual.Response := [required,nested,swapped,insideVariant]
def negatives : List Actual.Response := [UsedAudit.badJoined,OpenAudit.observed,badHead]

#guard positives.all (fun p =>
  let i := actual p
  (StructuredResume.run i).residual.isSome && RequiredParser.check i &&
  (RequiredParser.run i).alternatives.length == 1 &&
  !(RequiredParser.run i).residual.isSome)
#guard frozen.all (fun p =>
  let i := actual p
  (StructuredResume.run i).alternatives.length == 1 &&
  (RequiredParser.run i).alternatives.length == 1 && !(RequiredParser.check i))
#guard negatives.all (fun p =>
  let i := actual p
  (RequiredParser.run i).residual.isSome && (RequiredParser.run i).alternatives.isEmpty)

def parsed := RequiredParser.scan addThenDefault
theorem parsed_yes : parsed.isSome = true := by cbv
def layout := (parsed.get parsed_yes).val.normal
theorem layout_roster :
    layout.mandatory = [1] ∧ layout.constrained = [1,1] ∧
      (layout.cells 1).term = .pair b a := ⟨rfl,rfl,rfl⟩

theorem source_unchanged : (parsed.get parsed_yes).val.code = addThenDefault :=
  (parsed.get parsed_yes).property

end Yulang.I143.C686.RequiredAudit

#print axioms Yulang.I143.C686.RequiredDefault.exact_mask
#print axioms Yulang.I143.C686.RequiredDefault.exact_concrete
#print axioms Yulang.I143.C686.RequiredDefault.already_mask
#print axioms Yulang.I143.C686.RequiredDefault.redundant
#print axioms Yulang.I143.C686.RequiredParser.keep
#print axioms Yulang.I143.C686.RequiredParser.add
#print axioms Yulang.I143.C686.RequiredParser.scan
#print axioms Yulang.I143.C686.RequiredParser.entry
#print axioms Yulang.I143.C686.RequiredParser.readback
#print axioms Yulang.I143.C686.RequiredParser.settled
#print axioms Yulang.I143.C686.RequiredParser.deferred
#print axioms Yulang.I143.C686.RequiredAudit.layout_roster
#print axioms Yulang.I143.C686.RequiredAudit.source_unchanged
