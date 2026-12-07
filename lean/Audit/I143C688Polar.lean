import Yulang.I143PolarMeet688
import Audit.I143C688AdaptiveMeet

namespace Yulang.I143.C688.PolarAudit
open Yulang.I143.C687
open C683.LayoutAudit (actual a b declarative_top)
open C680.FreeAxisFamily (ar)
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)
abbrev T := Core.PresenceGeneration.TyTerm (Empty ⊕ Fin 2)

def negativeInter := AdaptiveMeetAudit.unsupported
def upperUnion : T := NegativeAudit.shape (ar (.pair a b) (.union (ar a b) (.variant 93 a)))
def nestedSigned : T := NegativeAudit.shape
  (ar (.pair (.inter (.variant 55 (ar a a)) (.variant 55 b)) b) (.pair a (.union a b)))
def negativeUnion : T := NegativeAudit.shape (ar (.pair (.union (ar a a) (.variant 77 a)) b) .top)
def upperInter : T := NegativeAudit.shape (ar (.pair a b) (.inter (ar a b) (.variant 93 a)))

def checkFlags (x : T) : Bool × Bool × Nat × Bool :=
  ((AdaptiveMeet.run (actual x)).residual.isSome,PolarMeet.check (actual x),
    (PolarMeet.run (actual x)).alternatives.length,(PolarMeet.run (actual x)).residual.isSome)

#guard [negativeInter,upperUnion,nestedSigned].all (fun t => checkFlags t == (true,false,0,true))
#guard [negativeUnion,upperInter].all (fun t => checkFlags t == (true,false,0,true))

def negativeSource : T := .inter (ar a a) (.variant 77 a)
def parsed := PolarMeet.parse false negativeSource
theorem has_view : parsed.isSome = true := by cbv
def plainUpper : T := ar (.pair a b) (.union (ar a b) (.variant 93 a))
theorem standalone_positive_union_checked : (PolarMeet.parse true plainUpper).isSome = true := by cbv
theorem opposite_polarity_not_checked : (PolarMeet.parse false (.union (ar a a) (.variant 77 a) : T)).isSome = false := by cbv

theorem same_negative_source : (parsed.get has_view).val.term = negativeSource :=
  (parsed.get has_view).property
theorem negative_endpoints :
    (parsed.get has_view).val.cut = .inter (.arrow .top .empty .bottom .empty) (.variant 77 .bottom) := rfl

theorem actual_positive_image (cert : PolarMeet.check (actual negativeInter) = true) :
    PipelineImage.Image (PolarMeet.run (actual negativeInter)) (.top,Common.rowEmpty) :=
  PolarMeet.readback _ cert _ (declarative_top _)

theorem negative_union_still_typable : Declarative (actual negativeUnion) (.top,Common.rowEmpty) :=
  declarative_top _

end Yulang.I143.C688.PolarAudit

#print axioms Yulang.I143.C688.PolarEnvelope.union
#print axioms Yulang.I143.C688.PolarEnvelope.inter
#print axioms Yulang.I143.C688.PolarEnvelope.fn
#print axioms Yulang.I143.C688.PolarEnvelope.pair
#print axioms Yulang.I143.C688.PolarEnvelope.variant
#print axioms Yulang.I143.C688.PolarMeet.rootBound
#print axioms Yulang.I143.C688.PolarMeet.meet
#print axioms Yulang.I143.C688.PolarMeet.exact
#print axioms Yulang.I143.C688.PolarAudit.has_view
#print axioms Yulang.I143.C688.PolarAudit.same_negative_source
#print axioms Yulang.I143.C688.PolarAudit.negative_endpoints
#print axioms Yulang.I143.C688.PolarAudit.actual_positive_image
#print axioms Yulang.I143.C688.PolarAudit.negative_union_still_typable

#print axioms Yulang.I143.C688.PolarAudit.standalone_positive_union_checked
#print axioms Yulang.I143.C688.PolarAudit.opposite_polarity_not_checked
