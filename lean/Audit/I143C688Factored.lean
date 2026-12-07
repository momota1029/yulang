import Yulang.I143FactoredResume688
import Audit.I143C688Headed

namespace Yulang.I143.C688.FactoredAudit
open Yulang.I143.C687
open C683.LayoutAudit (actual a b declarative_top)
open C680.FreeAxisFamily (ar)
open Yulang.I142.C677 (Declarative)
abbrev T := Core.PresenceGeneration.TyTerm (Empty ⊕ Fin 2)

def sameVariant := PolarAudit.nestedSigned
def samePair : T := NegativeAudit.shape (ar (.pair (.inter (.pair (ar a a) a) (.pair b (ar b b))) b) .top)
def sameTagUnion : T := NegativeAudit.shape (ar (.pair (.union (.variant 55 (ar a a)) (.variant 55 b)) b) .top)
def bothArrows : T := NegativeAudit.shape (ar (.pair (.inter (ar a a) (ar b b)) b) .top)

def flags (t : T) := ((StrongFieldResume.runActive (actual t)).residual.isSome,FactoredResume.checkActive (actual t),
  (FactoredResume.runActive (actual t)).alternatives.length,(FactoredResume.runActive (actual t)).residual.isSome)

#guard [sameVariant,samePair].all (fun t => flags t == (true,true,1,false))
#guard [sameTagUnion,bothArrows].all (fun t => flags t == (true,false,0,true))

def written : T := .inter (.variant 55 (ar a a)) (.variant 55 b)
theorem actual_factor :
    SameHeadFactor.normalize written = .variant 55 (.inter (ar a a) b) := by cbv
def newViews := FactoredField.closed written
#guard newViews.isSome
theorem authored_literal (have_views : newViews.isSome = true) : (newViews.get have_views).val.term = written := (newViews.get have_views).property

theorem actual_recovered_pair (cert : FactoredResume.checkActive (actual samePair) = true) :
    PipelineImage.Image (FactoredResume.runActive (actual samePair)) (.top,Common.rowEmpty) :=
  FactoredResume.readActive _ cert _ (declarative_top _)

theorem remaining_has_model : Declarative (actual bothArrows) (.top,Common.rowEmpty) :=
  declarative_top _

end Yulang.I143.C688.FactoredAudit

#print axioms Yulang.I143.C688.SameHeadFactor.variants
#print axioms Yulang.I143.C688.SameHeadFactor.pairs
#print axioms Yulang.I143.C688.SameHeadFactor.root_exact
#print axioms Yulang.I143.C688.SameHeadFactor.normalize_exact
#print axioms Yulang.I143.C688.SelectedPolar.selected
#print axioms Yulang.I143.C688.FactoredField.flipMeet
#print axioms Yulang.I143.C688.FactoredField.unionSlots
#print axioms Yulang.I143.C688.FactoredField.transported
#print axioms Yulang.I143.C688.FactoredField.transferPiece
#print axioms Yulang.I143.C688.FactoredField.mixedJoin
#print axioms Yulang.I143.C688.FactoredResume.exact
#print axioms Yulang.I143.C688.FactoredAudit.actual_factor
#print axioms Yulang.I143.C688.FactoredAudit.authored_literal
#print axioms Yulang.I143.C688.FactoredAudit.actual_recovered_pair
#print axioms Yulang.I143.C688.FactoredAudit.remaining_has_model
