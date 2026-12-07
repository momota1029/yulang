import Yulang.I143StrongFieldResume688
import Audit.I143C688Polar

namespace Yulang.I143.C688.HeadedAudit
open Yulang.I143.C687
open C683.LayoutAudit (actual a b declarative_top)
open C680.FreeAxisFamily (ar)
open Yulang.I142.C677 (Declarative)
abbrev T := Core.PresenceGeneration.TyTerm (Empty ⊕ Fin 2)
def meetCell : T := .inter (ar a a) (.variant 77 a)
def unionCell : T := .union (ar a a) (.variant 77 a)

theorem checked_both (b : Bool) : (HeadedDecoder.parse b meetCell).isSome = true ∧
    (HeadedDecoder.parse b unionCell).isSome = true := by cases b <;> constructor <;> cbv

def flags (x : T) := ((PolarMeet.run (actual x)).residual.isSome,
  StrongFieldResume.checkActive (actual x),
  (StrongFieldResume.runActive (actual x)).alternatives.length,
  (StrongFieldResume.runActive (actual x)).residual.isSome)

#guard [PolarAudit.negativeInter,PolarAudit.upperUnion,PolarAudit.negativeUnion,PolarAudit.upperInter].all
  (fun x => flags x == (true,true,1,false))
#guard flags PolarAudit.nestedSigned == (true,false,0,true)

theorem actual_nested_record_readback (cert : StrongFieldResume.checkActive (actual PolarAudit.negativeInter) = true) :
    PipelineImage.Image (StrongFieldResume.runActive (actual PolarAudit.negativeInter)) (.top,Common.rowEmpty) :=
  StrongFieldResume.readActive _ cert _ (declarative_top _)

theorem same_head_control_has_a_model :
    Declarative (actual PolarAudit.nestedSigned) (.top,Common.rowEmpty) :=
  declarative_top _

end Yulang.I143.C688.HeadedAudit

#print axioms Yulang.I143.C688.HeadProjection.tags_subset
#print axioms Yulang.I143.C688.HeadProjection.selected_role
#print axioms Yulang.I143.C688.HeadProjection.selected
#print axioms Yulang.I143.C688.HeadProjection.excluded
#print axioms Yulang.I143.C688.HeadedLattice.take_left
#print axioms Yulang.I143.C688.HeadedLattice.take_right
#print axioms Yulang.I143.C688.HeadedLattice.rebuild
#print axioms Yulang.I143.C688.HeadedLattice.union_same_heads
#print axioms Yulang.I143.C688.HeadedLattice.meetUpper
#print axioms Yulang.I143.C688.HeadedLattice.unionLower
#print axioms Yulang.I143.C688.HeadedDecoder.bound
#print axioms Yulang.I143.C688.HeadedDecoder.exact
#print axioms Yulang.I143.C688.StrongFieldJoin.den
#print axioms Yulang.I143.C688.StrongFieldJoin.mixedJoin
#print axioms Yulang.I143.C688.StrongFieldResume.exact
#print axioms Yulang.I143.C688.HeadedAudit.checked_both
#print axioms Yulang.I143.C688.HeadedAudit.actual_nested_record_readback
#print axioms Yulang.I143.C688.HeadedAudit.same_head_control_has_a_model
