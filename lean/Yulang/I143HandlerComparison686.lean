import Yulang.I143OutputDelivery686

namespace Yulang.I143.C686.HandlerComparison
open Common (Row Ty rowLe rowEmpty Subtype)
open CommonFinite (ProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T branches accepts)
open C681.ArgumentProjection (branchMeet guards observeArrow outer_exact)
open C685.ArrowShape (E O atStep probe_eq rowAll arg_of_bottom)
open C685.HeadDecision (onlyArrow shape)
open C685.HandlerExact (authored response anchor least least_exact)
open C682.NestedEnvelope (extreme)
open C681.ResultView (view)
open C680.FreeAxisFamily (unitTy row)
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

private theorem loose_step (Q : T) (e : E) (r : Nat) (m : List Nat) (o : O)
    (shape : MaskedProbeStep rowLe e (atStep r) m Q (.arrowResult .trivial))
    (seen : MaskedProbeStep rowLe e (atStep r) [] (.arrow .bottom rowEmpty .top rowAll) o) :
    MaskedProbeStep rowLe e (atStep r) m Q o := by
  induction Q generalizing m with
  | bottom => cases o <;> trivial
  | union l r il ir =>
    cases o <;> simp only [MaskedProbeStep] <;> first | trivial | exact ⟨il m shape.1,ir m shape.2⟩
  | inter l r il ir =>
    cases o <;> simp only [MaskedProbeStep] <;>
      first | trivial | exact shape.elim (fun h => Or.inl (il m h)) (fun h => Or.inr (ir m h))
  | mask more t ih =>
    cases o <;> simp only [MaskedProbeStep] <;> first | trivial | exact ih (m ++ more) shape
  | arrow a ri b ro =>
    cases o with
    | arrowArgument k => exact arg_of_bottom r _ _ seen
    | arrowResult p => cases p <;> first | trivial | contradiction
    | arrowInputRow _ => exact Common.rowLe_trans seen (Common.rowEmpty_le _)
    | arrowOutputRow _ => exact fun p _ => seen p trivial
    | _ => all_goals exact seen
  | _ => contradiction

def loose (Q : T) : Prop := onlyArrow Q = true ∧
    RowObservation.rowFold true (fun R => rowLe R rowEmpty) Q

theorem loose_exact (Q : T) (r : Nat) :
    ProducerLeAt rowLe r Q (.arrow .bottom rowEmpty .top rowEmpty) ↔ loose Q := by
  let e : E := ⟨fun _ => .top,fun _ => []⟩
  constructor
  · intro cmp
    exact ⟨(shape Q e r).mp ((producerLeAt_iff_probe _ _ _).mp cmp e (.arrowResult .trivial) (by cases r <;> trivial)),
      (RowObservation.out_probe Q e r rowEmpty).mp ((producerLeAt_iff_probe _ _ _).mp cmp e
        (.arrowOutputRow rowEmpty) (by rw [probe_eq]; exact Common.rowLe_refl _))⟩
  · rintro ⟨sh,empty⟩
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro env o seen
    cases o with
    | arrowOutputRow a =>
      exact (RowObservation.out_probe Q env r a).mpr
        (RowObservation.mono true _ _ Q (fun R h => Common.rowLe_trans h (Common.rowEmpty_le a)) empty)
    | _ =>
      all_goals
        have yes := (shape Q env r).mpr sh
        rw [probe_eq] at yes seen ⊢
        exact loose_step Q env r [] _ yes seen

def anchorAt (d r : Nat) (Q : T) : Prop :=
  match r with
  | 0 => True
  | i+1 => accepts i (Common.observeTy d (extreme true anchor)) (branches Q)

def middleChecks (d r : Nat) (Q : T) : Prop :=
  loose Q ∧ anchorAt d r Q ∧ OutputDelivery.checks d r (view Q)

theorem middle_exact (d r : Nat) (Q : T) :
    ProducerLeAt rowLe r Q (Common.observeTy (d+1) response.bound) ↔ middleChecks d r Q := by
  change ProducerLeAt rowLe r Q (.arrow (Common.observeTy d (extreme true anchor)) rowEmpty
    (Common.observeTy d C685.RankOne.candidate) rowEmpty) ↔ _
  cases r with
  | zero =>
    rw [C682.NestedEnvelope.target_zero,loose_exact,OutputDelivery.exact]
    simp [middleChecks,anchorAt]
  | succ r =>
    rw [C681.ResultView.target_full,loose_exact,OutputDelivery.exact]
    rfl

/-- The outer fixed-result guard remains a subtype comparison; the
frozen handler continuation's middle and nested candidate are factored.
No successful compiler entry or generic solver completeness is claimed. -/
def frozenChecks (key : Nat) (Targ : Ty) : Prop :=
  Subtype (Common.arrow .top rowEmpty unitTy (row key)) Targ ∧
    ∀ d r, ∀ C ∈ branches (Common.observeTy (d+1) Targ),
      if d = 0 then ProducerLeAt rowLe r (branchMeet C) (.arrow .bottom rowEmpty .bottom rowEmpty)
      else middleChecks (d-1) r (branchMeet C)

theorem frozen_exact (key : Nat) (out : Computation) :
    Declarative (C682.Actual.input key authored) out ↔ frozenChecks key out.1 := by
  refine (least_exact key out).trans ?_
  have discard : (Subtype (least key).1 out.1 ∧ rowLe rowEmpty out.2) ↔
      Subtype (least key).1 out.1 := ⟨And.left,fun h => ⟨h,Common.rowEmpty_le _⟩⟩
  refine discard.trans ?_
  change Subtype (Common.arrow response.bound rowEmpty unitTy (row key)) out.1 ↔ _
  refine (outer_exact out.1 response.bound unitTy rowEmpty (row key)).trans ?_
  apply and_congr_right
  intro _
  unfold guards
  constructor
  · intro h d r C mem
    cases d with
    | zero => exact h 0 r C mem
    | succ d =>
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      exact (middle_exact d r _).mp (h (d+1) r C mem)
  · intro h d r C mem
    cases d with
    | zero => exact h 0 r C mem
    | succ d =>
      apply (middle_exact d r _).mpr
      exact h (d+1) r C mem

end Yulang.I143.C686.HandlerComparison
