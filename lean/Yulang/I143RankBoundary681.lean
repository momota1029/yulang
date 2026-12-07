import Yulang.I143RankPackets681

/-! Low ranks and shallow approximations of the real repeated binder
have exact gates. Only their joint higher-rank/depth complement still
needs a quantified condition. This does not bound all needed ranks. -/
namespace Yulang.I143.C681.RankBoundary

open Common (Ty Row rowLe Subtype arrow)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe producerLe_iff_probe)
open Rectangles (T branches)
open ArgumentProjection (knownDomain branchMeet guards observeArrow)
open Yulang.I143.C679.NoFiniteProbes (edge inner)
open RankPackets (target_arrow)

private theorem zero_mono (A A' R R' : T) (ri ro : Row)
    (result : ProducerLeAt rowLe 0 R R') :
    ProducerLeAt rowLe 0 (.arrow A ri R ro) (.arrow A' ri R' ro) := by
  apply (producerLeAt_iff_probe 0 _ _).mpr
  intro e obs seen
  cases obs <;> try exact seen
  case arrowResult p => exact (producerLeAt_iff_probe 0 _ _).mp result e p seen

private theorem trans_at (n : Nat) {X Y Z : T}
    (left : ProducerLeAt rowLe n X Y) (right : ProducerLeAt rowLe n Y Z) :
    ProducerLeAt rowLe n X Z :=
  (producerLeAt_iff_probe n _ _).mpr (fun e o h =>
    (producerLeAt_iff_probe n _ _).mp left e o ((producerLeAt_iff_probe n _ _).mp right e o h))

theorem zero_ignores_input (Q A A' R : T) (ri ro : Row) :
    ProducerLeAt rowLe 0 Q (.arrow A ri R ro) ↔ ProducerLeAt rowLe 0 Q (.arrow A' ri R ro) :=
  ⟨fun h => trans_at 0 h (zero_mono _ _ _ _ _ _ ((producerLeAt_iff_probe 0 _ _).mpr (fun _ _ p => p))),
   fun h => trans_at 0 h (zero_mono _ _ _ _ _ _ ((producerLeAt_iff_probe 0 _ _).mpr (fun _ _ p => p)))⟩

theorem shallow (depth : Nat) (small : depth < 2) (a b : Ty) :
    Common.observeTy depth (knownDomain a) = Common.observeTy depth (knownDomain b) := by
  have cases : depth = 0 ∨ depth = 1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem rank_zero (depth : Nat) (Q : T) (a b : Ty) :
    ProducerLeAt rowLe 0 Q (Common.observeTy depth (knownDomain a)) ↔
      ProducerLeAt rowLe 0 Q (Common.observeTy depth (knownDomain b)) := by
  cases depth with
  | zero => rfl
  | succ depth =>
    unfold knownDomain edge
    rw [observeArrow,observeArrow]
    exact zero_ignores_input _ _ _ _ _ _

private theorem inner_zero (depth : Nat) (a : Ty) :
    ProducerLeAt rowLe 0 (Common.observeTy depth (inner a)) (Common.observeTy depth (inner .top)) := by
  cases depth with
  | zero => exact (producerLeAt_iff_probe 0 _ _).mpr (fun _ _ h => h)
  | succ depth =>
    unfold inner edge
    rw [observeArrow,observeArrow]
    exact zero_mono _ _ _ _ _ _
      (CommonEffectTypeNormalisation.subtype_top a depth 0)

/-- At rank one the top test covers every shared input, because the
positive-rank demand compares inner arrows at rank zero. -/
theorem rank_one (depth : Nat) (Q : T) (a : Ty)
    (tested : ProducerLeAt rowLe 1 Q (Common.observeTy depth (knownDomain .top))) :
    ProducerLeAt rowLe 1 Q (Common.observeTy depth (knownDomain a)) := by
  cases depth with
  | zero => exact tested
  | succ depth =>
    unfold knownDomain edge at tested ⊢
    rw [observeArrow] at tested ⊢
    obtain ⟨fixed,C,found,one⟩ := (target_arrow 0 _ _ _ _ _).mp tested
    exact (target_arrow 0 _ _ _ _ _).mpr
      ⟨fixed,C,found,fun D mem => trans_at 0 (inner_zero depth a) (one D mem)⟩

def hard (U : Ty) : Prop :=
  ∀ a depth rank, ∀ C ∈ branches (Common.observeTy ((depth+2)+1) U),
    ProducerLeAt rowLe (rank+2) (branchMeet C) (Common.observeTy (depth+2) (knownDomain a))

theorem guard_exact (U : Ty) :
    (∀ a, guards U (knownDomain a)) ↔ guards U (knownDomain .top) ∧ hard U := by
  constructor
  · intro all
    exact ⟨all .top,fun a d r C mem => all a (d+2) (r+2) C mem⟩
  · rintro ⟨topCheck,higher⟩ a d r C found
    by_cases small : d < 2
    · rw [shallow d small a .top]
      exact topCheck d r C found
    cases r with
    | zero => exact (rank_zero d _ .top a).mp (topCheck d 0 C found)
    | succ r =>
      cases r with
      | zero => exact rank_one d _ a (topCheck d 1 C found)
      | succ r =>
        have same : d = (d - 2) + 2 := by omega
        have found2 : C ∈ branches (Common.observeTy (((d-2)+2)+1) U) := by rw [← same]; exact found
        have result := higher a (d-2) r C found2
        rw [← same] at result
        exact result

open Yulang.I143.C680
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)

theorem real_split (key : Nat) (out : Computation) :
    Declarative (FreeAxisFamily.input key 0 1) out ↔
      Subtype (arrow .top Common.rowEmpty FreeAxisFamily.unitTy (FreeAxisFamily.row key)) out.1 ∧
        guards out.1 (knownDomain .top) ∧ hard out.1 :=
  (ArgumentProjection.real_condition key out).trans (and_congr Iff.rfl (guard_exact out.1))

end Yulang.I143.C681.RankBoundary
