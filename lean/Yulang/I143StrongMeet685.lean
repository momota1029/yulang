import Yulang.I143MeetResume685

namespace Yulang.I143.C685.StrongMeet
open Common (Ty Row rowLe)
open CommonFinite (ProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open ArrowShape (E O atStep probe_eq)
open C681.Rectangles (T branches)
open C681.AdaptiveTags (tags tagAt tagAt_eq next next_fresh swap swap_twice)
open C681.TagEquivariance (ty environment observation)
open FreshArrow (markIn used cleared)
open Yulang.I143.C684

private theorem clear_arg (d r k : Nat) (A : T) (f : k ∉ tags A)
    (h : atStep r A (markIn d k)) : atStep r A .bottom := by
  cases d with
  | zero => exact h
  | succ d =>
    cases r with
    | zero => trivial
    | succ r =>
      let e : E := ⟨fun _ => .top,fun _ => []⟩
      have marked : ProbeAt rowLe r e (tagAt d k) (.variant k .trivial) := by
        rw [tagAt_eq,probe_eq]
        exact ⟨rfl,by cases d <;> trivial⟩
      exact (producerLeAt_iff_probe _ _ _).mp (FreshArrow.forces A k r e f (h e _ marked))

def markedArrow (d k : Nat) (ri ro : Row) (B : T) : T :=
  .inter (tagAt d k) (.arrow (markIn d k) ri B ro)

theorem clear (d r k : Nat) (ri ro : Row) (B : T) (e : E) (o : O)
    (fresh : cleared k e o) (h : ProbeAt rowLe r e (markedArrow d k ri ro B) o) :
    ProbeAt rowLe r e (.arrow .bottom ri B ro) o := by
  rw [probe_eq,markedArrow,tagAt_eq] at h
  rw [probe_eq]
  cases o <;> simp only [MaskedProbeStep] at h ⊢ <;>
    first | trivial | try exact h.elim False.elim id
  case role n => exact h.elim (fun m => False.elim (fresh m)) id
  case variant l p => exact h.elim (fun m => fresh m.1.symm) id
  case arrowArgument n => exact clear_arg d r k _ fresh (h.elim False.elim id)

theorem forget (d r k : Nat) (ri ro : Row) (B Q : T)
    (freshQ : k ∉ tags Q) (freshB : k ∉ tags B)
    (h : ProducerLeAt rowLe r (markedArrow d k ri ro B) Q) :
    ProducerLeAt rowLe r (.arrow .bottom ri B ro) Q := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o seen
  let S := (tags Q ++ tags B) ++ used e o
  let j := next S
  have fj := next_fresh S
  let f := swap k j
  have sameQ : ty f Q = Q := C681.AdaptiveTags.swap_fixes Q k j freshQ
    (fun m => fj (List.mem_append_left _ (List.mem_append_left _ m)))
  have sameB : ty f B = B := C681.AdaptiveTags.swap_fixes B k j freshB
    (fun m => fj (List.mem_append_left _ (List.mem_append_right _ m)))
  have eq : ty f (.arrow .bottom ri B ro) = (.arrow .bottom ri B ro : T) := by
    change (.arrow .bottom ri (ty f B) ro : T) = .arrow .bottom ri B ro
    rw [sameB]
  have moved := (C681.TagEquivariance.probe f (swap_twice k j) r e Q o).mpr seen
  rw [sameQ] at moved
  have marked := (producerLeAt_iff_probe _ _ _).mp h _ _ moved
  have safe := FreshArrow.renamed_cleared k j e o (fun m => fj (List.mem_append_right _ m))
  have goal := (C681.TagEquivariance.probe f (swap_twice k j) r e (.arrow .bottom ri B ro) o)
  rw [eq] at goal
  exact goal.mp (clear d r k _ _ _ _ _ safe marked)

def child (d : Nat) (R : Ty) : T := match d with
  | 0 => .bottom
  | d+1 => Common.observeTy d R

theorem arrow_at_bottom (d : Nat) (ri ro : Row) (B : Ty) :
    Common.observeTy d (Common.arrow .bottom ri B ro) = .arrow .bottom ri (child d B) ro := by
  cases d <;> rfl

theorem observed (d k : Nat) (i : Fin n) (p : UpperContext.Upper (Fin n))
    (ls : Fin n → Ty) (stable : ∀ ls t, p.value (DualMeet.put i ls t) = p.value ls)
    (w : p.value ls = p.bound) (ri ro : Row) :
    Common.observeTy d
      (DualMeet.family i p ri ro (DualMeet.put i ls (C679.NoFiniteProbes.tagged k))) =
        markedArrow d k ri ro (child d p.bound) := by
  simp only [DualMeet.family,DualMeet.at_self,stable,w]
  cases d <;> rfl

def selector (i : Fin n) (p : UpperContext.Upper (Fin n))
    (stable : ∀ ls t, p.value (DualMeet.put i ls t) = p.value ls)
    (w : Fin n → Ty) (attained : p.value w = p.bound)
    (ri ro : Row) : Directional.Selector (Fin n) where
  value := DualMeet.family i p ri ro
  bound := Common.arrow .bottom ri p.bound ro
  bracket := (DualMeet.argUpper i p stable ri ro).bracket
  choose := by
    intro d r Q all
    let B := child d p.bound
    let S := tags Q ++ tags B
    let k := next S
    have fresh := next_fresh S
    obtain ⟨xs,mem,tests⟩ := all (DualMeet.put i w (C679.NoFiniteProbes.tagged k))
    refine ⟨xs,mem,fun t ht => ?_⟩
    have obs := tests t ht
    rw [observed d k i p w stable attained ri ro] at obs
    rw [arrow_at_bottom]
    exact forget d r k ri ro B t
      (fun x => fresh (List.mem_append_left _ (C681.StableTagSupport.branch_support Q xs mem t ht x)))
      (fun x => fresh (List.mem_append_right _ x)) obs

def flipped (i : Fin n) (p : UpperContext.Upper (Fin n))
    (stable : ∀ ls t, p.value (DualMeet.put i ls t) = p.value ls)
    (w : Fin n → Ty) (attained : p.value w = p.bound)
    (ri ro : Row) : Directional.Selector (Fin n) where
  value := DualMeet.familyFlip i p ri ro
  bound := Common.arrow .bottom ri p.bound ro
  bracket := (DualMeet.flip i p stable ri ro).bracket
  choose := by
    intro d r Q all
    apply (selector i p stable w attained ri ro).choose d r Q
    intro ls
    obtain ⟨B,found,tests⟩ := all ls
    refine ⟨B,found,fun t ht => ?_⟩
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o h
    have backwards := (producerLeAt_iff_probe _ _ _).mp (tests t ht) e o h
    exact (CommonFinite.probeAt_inter _ _ _ _).mpr
      (Or.comm.mp ((CommonFinite.probeAt_inter _ _ _ _).mp backwards))

end Yulang.I143.C685.StrongMeet
