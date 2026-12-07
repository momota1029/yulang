import Yulang.I143ArrowShape685

namespace Yulang.I143.C685.RankOne
open ArrowShape
open C681.Rectangles (T)
open Common (Ty Row rowLe rowEmpty Subtype)
open CommonFinite (Observation ProbeAt ProbeStep MaskedProbeStep ProducerLeAt
  producerLeAt_iff_probe)
open Yulang.I143.C684

def candidate : Ty := Common.arrow weak rowEmpty .bottom rowEmpty
def seed (x : Ty) : Fin 2 → Ty := Fin.cases x (fun _ => .bottom)

theorem atSucc (d : Nat) (v : Fin 2 → Ty) :
    Common.observeTy (d+1) (ConflictTag.family v) =
      .union (Common.observeTy (d+1) (v 0))
        (.arrow (Common.observeTy d (v 0)) rowEmpty (Common.observeTy d (v 1)) rowEmpty) := rfl

theorem candSucc (d : Nat) :
    Common.observeTy (d+1) candidate =
      .arrow (Common.observeTy d weak) rowEmpty .bottom rowEmpty := rfl

theorem wide_at_zero (d : Nat) (e : E) (o : O) :
    ProbeAt rowLe 0 e (Common.observeTy d wide) o ↔
      ProbeAt rowLe 0 e (Common.observeTy d weak) o := by
  rw [probe_eq,probe_eq]
  cases d <;> cases o <;> rfl

theorem wide_arg (d : Nat) (e : E) (k : Nat) :
    ProbeAt rowLe 1 e (Common.observeTy (d+1) wide) (.arrowArgument k) := by
  change atStep 1 (e.types k) .top
  intro p o h
  cases o <;> simp_all [ProbeAt,ProbeStep,MaskedProbeStep]

private theorem positive_arrow (d r : Nat) (v : Fin 2 → Ty) (e : E) (k : Nat)
    (seen : ProbeAt rowLe (r+1) e (Common.observeTy (d+1) (ConflictTag.family v)) (.arrowArgument k)) :
    ProbeAt rowLe (r+1) e (Common.observeTy (d+1) candidate) (.arrowArgument k) := by
  rw [atSucc,CommonFinite.probeAt_union] at seen
  rw [candSucc]
  have shape : ProbeAt rowLe r e (Common.observeTy d (v 0)) (.arrowResult .trivial) := by
    have h := seen.1
    rw [probe_eq] at h ⊢
    exact argument_shape _ e e _ _ (d+1) d _ _ [] k h
  have below := weaken (v 0) d r e shape
  change atStep (r+1) (e.types k) (Common.observeTy d weak)
  intro p o h
  exact seen.2 p o ((producerLeAt_iff_probe _ _ _).mp below p o h)

theorem lower_bound (v : Fin 2 → Ty) : Common.Subtype candidate (ConflictTag.family v) := by
  intro d r
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  cases d with
  | zero =>
    change ProbeAt rowLe r e (.union _ (.arrow .bottom rowEmpty .bottom rowEmpty)) o at h
    exact ((CommonFinite.probeAt_union r _ _ o).mp h).2
  | succ d =>
    case _ =>
      cases o with
      | arrowArgument k =>
        cases r with
        | zero => trivial
        | succ r => exact positive_arrow d r v e k h
      | _ =>
        rw [atSucc,CommonFinite.probeAt_union] at h
        have h := h.2
        rw [candSucc]
        all_goals
          rw [probe_eq] at h ⊢
          first | exact h | contradiction | cases ‹O› <;> simp [MaskedProbeStep]

theorem one_transfer (d : Nat) (Q : T)
    (all : ∀ v, ProducerLeAt rowLe 1 Q (Common.observeTy d (ConflictTag.family v))) :
    ProducerLeAt rowLe 1 Q (Common.observeTy d candidate) := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  cases d with
  | zero =>
    exact (producerLeAt_iff_probe _ _ _).mp (all (seed .bottom)) e o
      ((CommonFinite.probeAt_union 1 _ _ o).mpr ⟨by cases o <;> trivial,h⟩)
  | succ d =>
    cases o with
    | arrowArgument k =>
      have each := (producerLeAt_iff_probe _ _ _).mp (all (seed wide)) e (.arrowArgument k)
      apply each
      rw [atSucc,CommonFinite.probeAt_union]
      refine ⟨wide_arg d e k,?_⟩
      change atStep 1 (e.types k) (Common.observeTy d wide)
      rw [candSucc] at h
      change atStep 1 (e.types k) (Common.observeTy d weak) at h
      intro p t w
      exact h p t ((wide_at_zero d p t).mp w)
    | _ =>
      all_goals
        apply (producerLeAt_iff_probe _ _ _).mp (all (seed .bottom)) e _
        rw [atSucc,CommonFinite.probeAt_union]
        rw [candSucc] at h
        refine ⟨?_,?_⟩ <;> rw [probe_eq] at h ⊢ <;> first | exact h | trivial

theorem comparison_iff (d : Nat) (Q : T) :
    ProducerLeAt rowLe 1 Q (Common.observeTy d candidate) ↔
      ∀ v, ProducerLeAt rowLe 1 Q (Common.observeTy d (ConflictTag.family v)) := by
  refine ⟨?_,one_transfer d Q⟩
  intro lower v
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  exact (producerLeAt_iff_probe _ _ _).mp lower e o
    ((producerLeAt_iff_probe _ _ _).mp (lower_bound v d 1) e o h)

theorem not_old_lower (d r : Nat) :
    ¬ ProducerLeAt rowLe (r+1) (Common.observeTy (d+1) candidate)
      (Common.observeTy (d+1) ConflictRankZero.lower) := by
  intro compare
  let e : E := ⟨fun _ => .base .bool,fun _ => []⟩
  have h := (producerLeAt_iff_probe _ _ _).mp compare e (.arrowArgument 0)
    (ScalarProbeGap.bottom_candidate_admits r e 0)
  rw [candSucc] at h
  change atStep (r+1) (e.types 0) (Common.observeTy d weak) at h
  have arrowShape : ProbeAt rowLe r e (Common.observeTy d weak) (.arrowResult .trivial) := by
    cases d <;> cases r <;> trivial
  have nope := h e (.arrowResult .trivial) arrowShape
  cases r <;> simp [e,ProbeAt,ProbeStep,MaskedProbeStep] at nope

theorem old_transfer_false (d r : Nat) :
    ¬ (∀ Q, (∀ v, ProducerLeAt rowLe (r+1) Q
        (Common.observeTy (d+1) (ConflictTag.family v))) →
        ProducerLeAt rowLe (r+1) Q
          (Common.observeTy (d+1) ConflictRankZero.lower)) := by
  intro falseTransfer
  exact not_old_lower d r
    (falseTransfer (Common.observeTy (d+1) candidate) (fun v => lower_bound v (d+1) (r+1)))


end Yulang.I143.C685.RankOne
