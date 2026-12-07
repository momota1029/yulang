import Yulang.I143AdaptiveMeet688
import Audit.I143C688Cross

namespace Yulang.I143.C688.AdaptiveMeetAudit
open Yulang.I143.C687
open C683.LayoutAudit (actual a b declarative_top)
open C680.FreeAxisFamily (ar)
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)
abbrev T := Core.PresenceGeneration.TyTerm (Empty ⊕ Fin 2)

def identity := VariantAudit.incompatible
def recordResult : T := NegativeAudit.shape (ar (.pair (.variant 61 (ar a (.required 64 a))) b) .top)
def nestedDomain : T := NegativeAudit.shape (ar (.pair (.variant 61 (ar (ar a a) a)) b) .top)
def negativeResult : T := ProductDependentAudit.contrary
def repeated : T := NegativeAudit.shape (ar (.pair (.variant 71 (ar a a)) (.pair a (.variant 72 (ar a a))))
  (.pair a b))
def sharedRecordPayload : T := NegativeAudit.shape (ar (.pair a b) (.recordDefault 75 (.required 74 a) b))
def unsupported : T := NegativeAudit.shape (ar (.pair (.inter (ar a a) (.variant 77 a)) b) .top)

def flags (x : T) : Bool × Bool × Nat × Bool :=
  ((CrossDecoder.run (actual x)).residual.isSome,AdaptiveMeet.check (actual x),
    (AdaptiveMeet.run (actual x)).alternatives.length,(AdaptiveMeet.run (actual x)).residual.isSome)

#guard [identity,recordResult,nestedDomain,negativeResult,repeated,sharedRecordPayload].all
  (fun t => flags t == (true,true,1,false))
#guard flags unsupported == (true,false,0,true)

def authored : T := .inter a (ar (.pair (.variant 61 (ar (ar a a) a)) b) .top)
def parsed := AdaptiveMeet.direct authored

theorem parsed_yes : parsed.isSome = true := by cbv
theorem authored_instance : (parsed.get parsed_yes).val.term = authored := (parsed.get parsed_yes).property
theorem scoped_endpoint :
    (parsed.get parsed_yes).val.pol true =
      .arrow (.pair (.variant 61 (.arrow (.arrow .bottom .empty .top .empty) .empty .bottom .empty)) .bottom)
        .empty .top .empty := rfl

theorem unsupported_typable : Declarative (actual unsupported) (.top,Common.rowEmpty) :=
  declarative_top _

theorem nested_has_result (cert : AdaptiveMeet.check (actual nestedDomain) = true) :
    PipelineImage.Image (AdaptiveMeet.run (actual nestedDomain)) (.top,Common.rowEmpty) :=
  AdaptiveMeet.readback _ cert _ (declarative_top _)

end Yulang.I143.C688.AdaptiveMeetAudit

#print axioms Yulang.I143.C688.FreshRootRemoval.root_variant_any
#print axioms Yulang.I143.C688.FreshRootRemoval.impossible_every
#print axioms Yulang.I143.C688.FreshRootRemoval.fresh_head
#print axioms Yulang.I143.C688.FreshRootRemoval.role_preserved
#print axioms Yulang.I143.C688.FreshRootRemoval.role_restored
#print axioms Yulang.I143.C688.FreshRootRemoval.drop
#print axioms Yulang.I143.C688.AdaptiveMeet.bound
#print axioms Yulang.I143.C688.AdaptiveMeet.exact_lower
#print axioms Yulang.I143.C688.AdaptiveMeet.exact_upper
#print axioms Yulang.I143.C688.AdaptiveMeet.piece
#print axioms Yulang.I143.C688.AdaptiveMeet.exact
#print axioms Yulang.I143.C688.AdaptiveMeetAudit.parsed_yes
#print axioms Yulang.I143.C688.AdaptiveMeetAudit.authored_instance
#print axioms Yulang.I143.C688.AdaptiveMeetAudit.scoped_endpoint
#print axioms Yulang.I143.C688.AdaptiveMeetAudit.unsupported_typable
#print axioms Yulang.I143.C688.AdaptiveMeetAudit.nested_has_result
