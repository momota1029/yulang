import Yulang.I143NestedActual682
import Yulang.I143LatticeBoundary682

namespace Yulang.I143.C682.NestedAudit

open Actual (actual least typed_least)
open Yulang.I142.C677 (Declarative infer Input)
open CommonEffectRequestGeneration (Computation)
open Yulang.Core.PresenceGeneration (TyTerm Comp)

#guard (infer actual).residual.isSome
#guard (C681.FullySharedResume.resume actual).alternatives.isEmpty
#guard (C681.FullySharedResume.resume actual).residual.isSome
#guard NestedResume.check actual
#guard (NestedResume.resume actual).alternatives.length == 1
#guard !(NestedResume.resume actual).residual.isSome

theorem exact_actual (checked : NestedResume.check actual = true) (out : Computation) :
    (∃ a ∈ (NestedResume.resume actual).alternatives, ∃ (rows : a.RParameters) (values : a.VParameters),
      Common.CompEquivalent (a.instantiate rows values) out) ↔ Comp.le Common.model (least 31) out := by
  constructor
  · rintro ⟨a,m,rs,vs,eq⟩
    have low := (Actual.least_exact 31 _).mp (NestedResume.sound actual Actual.actual_admissible a m rs vs)
    exact ⟨Common.subtype_trans low.1 eq.1.1,Common.rowLe_trans low.2 eq.2.1⟩
  · intro lo
    exact NestedResume.readback actual checked out ((Actual.least_exact 31 out).mpr lo)

theorem latent_head (key : Nat) (o : Common.Occurrence) :
    (least key).1 = Common.arrow (NestedEnvelope.extreme false Actual.shape)
      Common.rowEmpty C680.FreeAxisFamily.unitTy (C680.FreeAxisFamily.row key) ∧ ¬ (least key).2 o :=
  ⟨rfl,False.elim⟩

private def bothEnds : TyTerm (Empty ⊕ Fin 2) := .var (.inr 0)
private def effectLocal : TyTerm (Empty ⊕ Fin 2) :=
  .arrow bothEnds (.var (.inr 0)) .top .empty

theorem two_sided_stays :
    (NestedRewrite.detect bothEnds bothEnds).isNone = true := by cbv

theorem local_row_stays :
    (NestedRewrite.detect effectLocal (.top : TyTerm (Empty ⊕ Fin 2))).isNone = true := by cbv

theorem right_test :
    (NestedRewrite.detect (.bottom : TyTerm (Empty ⊕ Fin 2)) bothEnds).isSome = true := by cbv

theorem separate_ends_unsound : (∀ a : Common.Ty, Common.Subtype a a) ∧ ¬ Common.Subtype .top .bottom := by
  refine ⟨Common.subtype_refl,?_⟩
  intro bad
  let e : CommonFinite.Environment Common.Row := ⟨fun _ => .top,fun _ => []⟩
  have h := (CommonFinite.producerLe_iff_probe _ _).mp (bad 0) 0 e .impossible
    (CommonFinite.probeAt_bottom _ _)
  exact h

def mixed : NestedRewrite.Shape 2 Empty :=
  .fn (.variant 4 (.pair (.hole 0) (.hole 1))) .empty
    (.pair (.fn (.hole 1) .empty (.hole 0) .empty) (.variant 7 (.hole 0))) .empty

def field : NestedRewrite.Shape 2 Empty :=
  .fn (.fn (.fn (.hole 0) .empty (.hole 0) .empty) .empty (.hole 0) .empty) .empty
    (.required false 2 (.pair (.hole 0) (.hole 1))) .empty

def mixedInput : Input 1 := Actual.input 31 mixed.encode
def fieldInput : Input 1 := Actual.input 31 field.encode

#guard (C681.FullySharedResume.resume mixedInput).residual.isSome
#guard (C681.FullySharedResume.resume fieldInput).residual.isSome
#guard NestedResume.check mixedInput
#guard NestedResume.check fieldInput
#guard (NestedResume.resume mixedInput).alternatives.length == 1
#guard (NestedResume.resume fieldInput).alternatives.length == 1
#guard !(NestedResume.resume mixedInput).residual.isSome
#guard !(NestedResume.resume fieldInput).residual.isSome

theorem mixed_least (out : Computation) :
    Declarative mixedInput out ↔ Comp.le Common.model (Actual.templateLeast 31 mixed) out :=
  Actual.template_exact _ _ _

theorem field_least (out : Computation) :
    Declarative fieldInput out ↔ Comp.le Common.model (Actual.templateLeast 31 field) out :=
  Actual.template_exact _ _ _

open C680.FreeAxisFamily (ar localTy)
def defaultResponse : Actual.Response :=
  ar (ar (ar (localTy 0) (localTy 0)) (localTy 0)) (.recordDefault 8 (.required 1 (localTy 0)) (localTy 1))

def dayBoundary : Input 1 := Actual.input 31 defaultResponse

theorem boundary_typed : Declarative dayBoundary (.top,Common.rowEmpty) :=
  (Actual.family 31 defaultResponse _).mpr (fun _ => CommonEffectTypeNormalisation.subtype_top _)

#guard (NestedResume.resume dayBoundary).residual.isSome
#guard (NestedResume.resume dayBoundary).alternatives.isEmpty

open C681.Rectangles (T)
theorem field_packets_distinct :
    FieldChannels.parts 8 (.emptyRecord : T) [] false = [] ∧
    FieldChannels.parts 8 (.emptyRecord : T) [] true = [[.top]] ∧
    FieldChannels.parts 8 (.exactEmpty : T) [] true = [[]] ∧
    FieldChannels.parts 8 (.exactEmpty : T) [8] true = [[.top]] := by
  refine ⟨?_,?_,?_,?_⟩ <;> cbv

end Yulang.I143.C682.NestedAudit

#print axioms Yulang.I143.C682.CaptureRestore.ty_closed
#print axioms Yulang.I143.C682.CovariantChannels.packet_mask
#print axioms Yulang.I143.C682.CovariantChannels.view_exact
#print axioms Yulang.I143.C682.CovariantChannels.pair_target
#print axioms Yulang.I143.C682.CovariantChannels.pair_source
#print axioms Yulang.I143.C682.CovariantChannels.variant_target
#print axioms Yulang.I143.C682.CovariantChannels.variant_source
#print axioms Yulang.I143.C682.FieldChannels.packet_mask
#print axioms Yulang.I143.C682.FieldChannels.supports
#print axioms Yulang.I143.C682.FieldChannels.required_source
#print axioms Yulang.I143.C682.FieldChannels.required_target
#print axioms Yulang.I143.C682.NestedEnvelope.brackets
#print axioms Yulang.I143.C682.NestedEnvelope.view_tags
#print axioms Yulang.I143.C682.NestedEnvelope.target_zero
#print axioms Yulang.I143.C682.NestedEnvelope.finite
#print axioms Yulang.I143.C682.NestedEnvelope.concrete_upper
#print axioms Yulang.I143.C682.NestedEnvelope.concrete_lower
#print axioms Yulang.I143.C682.NestedEnvelope.concrete_outer_least
#print axioms Yulang.I143.C682.NestedRewrite.Shape.encode_exact
#print axioms Yulang.I143.C682.NestedRewrite.Shape.extreme_exact
#print axioms Yulang.I143.C682.NestedRewrite.Atom.exact
#print axioms Yulang.I143.C682.NestedRewrite.detect_exact
#print axioms Yulang.I143.C682.NestedRewrite.pass_exact
#print axioms Yulang.I143.C682.NestedResume.sound
#print axioms Yulang.I143.C682.NestedResume.pending_exact
#print axioms Yulang.I143.C682.NestedResume.readback
#print axioms Yulang.I143.C682.NestedResume.rejected_sound
#print axioms Yulang.I143.C682.Actual.action_least
#print axioms Yulang.I143.C682.Actual.action_typed
#print axioms Yulang.I143.C682.Actual.family
#print axioms Yulang.I143.C682.Actual.least_exact
#print axioms Yulang.I143.C682.Actual.template_exact
#print axioms Yulang.I143.C682.NestedAudit.exact_actual
#print axioms Yulang.I143.C682.NestedAudit.latent_head
#print axioms Yulang.I143.C682.NestedAudit.two_sided_stays
#print axioms Yulang.I143.C682.NestedAudit.local_row_stays
#print axioms Yulang.I143.C682.NestedAudit.right_test
#print axioms Yulang.I143.C682.NestedAudit.separate_ends_unsound
#print axioms Yulang.I143.C682.NestedAudit.mixed_least
#print axioms Yulang.I143.C682.NestedAudit.field_least
#print axioms Yulang.I143.C682.NestedAudit.boundary_typed
#print axioms Yulang.I143.C682.NestedAudit.field_packets_distinct
#print axioms Yulang.I143.C682.LatticeBoundary.finite_role
#print axioms Yulang.I143.C682.LatticeBoundary.literal_tag_tests_not_exact
#print axioms Yulang.I143.C682.LatticeBoundary.this_lower_exists
