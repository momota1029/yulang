import Yulang.I145ResidualGateC696
import Yulang.I144EchoReceiptC691
import Yulang.I143EchoApply687

namespace Yulang.I145.C696.Readback
open Yulang.I144
open Yulang.I143.C687
open Yulang.I142.C677 (Input Declarative)
open Yulang.I141.C675 (Alternative)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)

-- The existing code, rather than a new family of semantic functions.
def ExistingGroundUp (a : Yulang.I141.C675.Alternative s) (out : Computation) : Prop :=
  ∃ (r : a.RParameters) (v : a.VParameters), Comp.le Common.model (a.instantiate r v) out

theorem existing_ground_exact (i : Input s) (ad : i.Admissible)
    (checked : DeferredReceipt.checked i = true) (out : Computation) :
    Declarative i out ↔ ∃ a ∈ (Yulang.I143.C678.resume i).alternatives, ExistingGroundUp a out := by
  constructor
  · intro h
    obtain ⟨a,found,r,v,model⟩ := DeferredReceipt.checked_readback i checked out h
    exact ⟨a,found,r,v,⟨model.1.1,model.2.1⟩⟩
  · rintro ⟨a,found,r,v,below⟩
    exact Yulang.I143.C687.Subsumption.declarative i _ _
      (Yulang.I143.C678.resume_sound i ad a found r v) below

theorem existing_ground_principal (i : Input s) (ad : i.Admissible)
    (checked : DeferredReceipt.checked i = true) (least : Computation)
    (minimum : ∀ out, Declarative i out ↔ Comp.le Common.model least out) :
    ∃ a ∈ (Yulang.I143.C678.resume i).alternatives, ∀ out,
      Declarative i out ↔ ExistingGroundUp a out := by
  obtain ⟨a,found,r,v,below⟩ := (existing_ground_exact i ad checked least).mp
    ((minimum _).mpr (comp_refl _))
  refine ⟨a,found,fun out => ⟨?_,?_⟩⟩
  · intro yes
    exact ⟨r,v,le_trans _ _ _ below ((minimum out).mp yes)⟩
  · intro h
    exact (existing_ground_exact i ad checked out).mpr ⟨a,found,h⟩

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 10000 in
theorem echo_checker_accepts : DeferredReceipt.checked EchoApply.input = true :=
  C691.EchoReceipt.echo_receipt

theorem echo_existing_principal :
    ∃ a ∈ (Yulang.I143.C678.resume EchoApply.input).alternatives,
      ∀ out, Declarative EchoApply.input out ↔ ExistingGroundUp a out :=
  existing_ground_principal EchoApply.input EchoApply.close_admissible echo_checker_accepts
    EchoApply.minimum EchoApply.declarative_exact

theorem bad_callee_has_no_model (out : Computation) :
    ¬ Declarative Controls.badCallee out := by
  have check : LiteralCallReject.check Controls.badCallee = true := by decide
  intro yes
  exact LiteralCallReject.check_exact_negative Controls.badCallee check ⟨out,yes⟩

end Yulang.I145.C696.Readback
