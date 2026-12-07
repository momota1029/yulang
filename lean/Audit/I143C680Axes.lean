import Yulang.I143AxisFamily680

namespace Yulang.I143.C680.AxesAudit

open Yulang.I143.C679
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (TyTerm RowTerm)
open Yulang.I142.C677 (Input Declarative infer)
open AnnotatedFamily (ar boolTy)
open LetEta (comp_refl)

def supplied : TyTerm Empty := ar .bottom .top
def data : Input 1 := AxisFamily.input 31 supplied .bottom [71]
def edited : Input 1 := AxisFamily.input 31 supplied (.base .bool) [71]

#guard match infer data with | .rejected => true | _ => false
#guard match AxisResume.resume data with | .rejected => true | _ => false
#guard match infer edited with | .rejected => true | _ => false
#guard !(AxisResume.check data)

theorem positive : Declarative data
    (boolTy,(AnnotatedFamily.seen (s := 1) supplied .bottom [71]).2) :=
  (AxisFamily.family_exact 31 supplied .bottom [71] _).mpr
    ⟨Common.subtype_refl _,Common.subtype_refl _,comp_refl _⟩

theorem changed_untypable (out : Computation) : ¬ Declarative edited out := by
  intro h
  have impossible := ((AxisFamily.family_exact 31 supplied (.base .bool) [71] out).mp h).2.1
  exact CommonRigidHeadInspection.rigid_mismatch rfl rfl
    (by decide) (by decide) (by decide) impossible

private def c : StructuredUpper.Capture Empty :=
  ⟨.empty,.empty,.empty,.empty,.empty,.empty,.base .unit,.base .unit,
    ar .bottom .top,.bottom⟩

private def original : AxesUpper.Axes 3 Empty := ⟨0,1,2,c⟩

private def lifted : Formula 1 ((Empty ⊕ Fin 3) ⊕ Fin 0) :=
  .core (.tyLe (original.sides.1.rename Sum.inl) (original.sides.2.rename Sum.inl))

private def fakeInside : TyTerm (Option (Empty ⊕ Fin 3)) :=
  match original.sides.1.rename some with
  | .arrow x ri result _ => .arrow x ri result (.var none)
  | t => t

private def witnessRow : Formula 1 (Empty ⊕ Fin 3) :=
  .existsSlot (.core (.tyLe fakeInside (original.sides.2.rename some)))

private def insideChoice : Formula 1 (Empty ⊕ Fin 3) :=
  .or (.existsTypes 0 lifted) (.core .top)

#guard ((AxesUpper.factor some (.existsTypes 0 lifted)).tests.length == 1)
#guard (AxesUpper.factor some witnessRow).tests.isEmpty
#guard (AxesUpper.factor some insideChoice).tests.isEmpty

theorem keeps_inner_row : (AxesUpper.factor some witnessRow).tests.isEmpty = true := by cbv

theorem no_live_or_movement : (AxesUpper.factor some insideChoice).tests.isEmpty = true := by cbv

end Yulang.I143.C680.AxesAudit

#print axioms Yulang.I143.C680.AxesUpper.axes_conditions
#print axioms Yulang.I143.C680.AxesUpper.recognise_exact
#print axioms Yulang.I143.C680.AxesUpper.factor_exact
#print axioms Yulang.I143.C680.AxesUpper.erasePreferred_exact
#print axioms Yulang.I143.C680.AxesUpper.pass_exact
#print axioms Yulang.I143.C680.ResidualStage.resume_sound
#print axioms Yulang.I143.C680.ResidualStage.pending_exact
#print axioms Yulang.I143.C680.ResidualStage.check_readback
#print axioms Yulang.I143.C680.ResidualStage.certified_rejection
#print axioms Yulang.I143.C680.AxisResume.prepare_exact
#print axioms Yulang.I143.C680.AxisFamily.handler_exact
#print axioms Yulang.I143.C680.AxisFamily.family_exact
#print axioms Yulang.I143.C680.AxesAudit.positive
#print axioms Yulang.I143.C680.AxesAudit.changed_untypable
#print axioms Yulang.I143.C680.AxesAudit.keeps_inner_row
#print axioms Yulang.I143.C680.AxesAudit.no_live_or_movement
