import Yulang.I143UsedFallbackResume685

namespace Yulang.I143.C685.SelfResult
open Common (Ty Row rowLe)
open CommonFinite (ProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open ArrowShape (E O probe_eq)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags tagAt tagAt_eq next next_fresh swap swap_twice)
open C681.TagEquivariance (ty environment observation)
open FreshArrow (markIn output used cleared)
open StrongMeet (markedArrow)
open Yulang.I143.C684

def usedResult (e : E) : O → List Nat
  | .arrowResult o => used e o
  | _ => []

def clearedResult (i : Nat) (e : E) : O → Prop
  | .arrowResult o => cleared i e o
  | _ => True

theorem renamed_result (i j : Nat) (e : E) (o : O) (fresh : j ∉ usedResult e o) :
    clearedResult i (environment (swap i j) e) (observation (swap i j) o) := by
  cases o <;> try trivial
  case arrowResult p => exact FreshArrow.renamed_cleared i j e p fresh

private theorem tag_trivial (i d r : Nat) (e : E) (q : O) (c : cleared i e q)
    (h : ProbeAt rowLe r e (tagAt d i) q) : q = .trivial := by
  rw [probe_eq,tagAt_eq] at h
  cases q <;> simp only [MaskedProbeStep] at h <;> first | rfl | try contradiction
  case variant k _ => exact False.elim (c h.1.symm)

theorem clear (d r i : Nat) (ri ro : Row) (e : E) (o : O)
    (c : cleared i e o) (result : clearedResult i e o)
    (h : ProbeAt rowLe r e (markedArrow d i ri ro (markIn d i)) o) :
    ProbeAt rowLe r e (.arrow .bottom ri (output d) ro) o := by
  have basic := StrongMeet.clear d r i ri ro (markIn d i) e o c h
  cases o with
  | arrowResult q =>
    cases d with
    | zero => exact basic
    | succ d =>
      have seen : ProbeAt rowLe r e (tagAt d i) q := by
        rw [probe_eq] at basic ⊢
        exact basic
      have trivial := tag_trivial i d r e q result seen
      subst q
      rw [probe_eq]
      trivial
  | _ => all_goals rw [probe_eq] at basic ⊢; exact basic

theorem forget (d r i : Nat) (ri ro : Row) (Q : T) (fresh : i ∉ tags Q)
    (h : ProducerLeAt rowLe r (markedArrow d i ri ro (markIn d i)) Q) :
    ProducerLeAt rowLe r (.arrow .bottom ri (output d) ro) Q := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o seen
  let S := tags Q ++ (used e o ++ usedResult e o)
  let j := next S
  have fj := next_fresh S
  let f := swap i j
  have qEq : ty f Q = Q := C681.AdaptiveTags.swap_fixes Q i j fresh
    (fun m => fj (List.mem_append_left _ m))
  have goalEq : ty f (.arrow .bottom ri (output d) ro) = (.arrow .bottom ri (output d) ro : T) := by
    cases d <;> rfl
  have test := (C681.TagEquivariance.probe f (swap_twice i j) r e Q o).mpr seen
  rw [qEq] at test
  have marked := (producerLeAt_iff_probe _ _ _).mp h _ _ test
  have root := FreshArrow.renamed_cleared i j e o
    (fun m => fj (List.mem_append_right _ (List.mem_append_left _ m)))
  have out := renamed_result i j e o
    (fun m => fj (List.mem_append_right _ (List.mem_append_right _ m)))
  have equiv := C681.TagEquivariance.probe f (swap_twice i j) r e (.arrow .bottom ri (output d) ro) o
  rw [goalEq] at equiv
  exact equiv.mp (clear d r i ri ro _ _ root out marked)

def family (reverse : Bool) (i : Fin n) (ri ro : Row) (ls : Fin n → Ty) : Ty :=
  let x := ls i
  let a := Common.arrow x ri x ro
  if reverse then .inter a x else .inter x a

def upperTy (ri ro : Row) : Ty := Common.arrow .bottom ri .top ro

theorem bracket (reverse : Bool) (i : Fin n) (ri ro : Row) (ls : Fin n → Ty) :
    Common.Subtype (family reverse i ri ro ls) (upperTy ri ro) := by
  have a : Common.Subtype (Common.arrow (ls i) ri (ls i) ro) (upperTy ri ro) :=
    C679.ArrowJoin.arrow_mono _ _ (CommonEffectTypeNormalisation.bottom_subtype _)
      (CommonEffectTypeNormalisation.subtype_top _)
  cases reverse
  · exact Common.subtype_trans (((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl _)).2) a
  · exact Common.subtype_trans (((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl _)).1) a

def tagged (k : Nat) : Fin n → Ty := fun _ => C679.NoFiniteProbes.tagged k

theorem marked_value (d k : Nat) (i : Fin n) (ri ro : Row) :
    Common.observeTy d (family false i ri ro (tagged k)) =
      markedArrow d k ri ro (markIn d k) := by
  cases d <;> rfl

theorem upper_at (d : Nat) (ri ro : Row) :
    Common.observeTy d (upperTy ri ro) = .arrow .bottom ri (output d) ro := by
  cases d <;> rfl

theorem choose_transfer (d r k : Nat) (reverse : Bool) (i : Fin n) (ri ro : Row) (Q : T)
    (fresh : k ∉ tags Q)
    (h : ProducerLeAt rowLe r (Common.observeTy d (family reverse i ri ro (tagged k))) Q) :
    ProducerLeAt rowLe r (Common.observeTy d (upperTy ri ro)) Q := by
  rw [upper_at]
  apply forget d r k _ _ Q fresh
  rw [← marked_value d k i ri ro]
  cases reverse
  · exact h
  · apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o seen
    have old := (producerLeAt_iff_probe _ _ _).mp h e o seen
    exact (CommonFinite.probeAt_inter _ _ _ _).mpr
      (Or.comm.mp ((CommonFinite.probeAt_inter _ _ _ _).mp old))

def select (reverse : Bool) (i : Fin n) (ri ro : Row) : Directional.Selector (Fin n) where
  value := family reverse i ri ro
  bound := upperTy ri ro
  bracket := bracket reverse i ri ro
  choose := by
    intro d r Q all
    let k := next (tags Q)
    obtain ⟨B,mem,tests⟩ := all (tagged k)
    exact ⟨B,mem,fun t ht => choose_transfer d r k reverse i ri ro t
      (fun m => next_fresh _ (C681.StableTagSupport.branch_support Q B mem t ht m)) (tests t ht)⟩

def upper (reverse : Bool) (i : Fin n) (ri ro : Row) : UpperContext.Upper (Fin n) where
  value := family reverse i ri ro
  bound := upperTy ri ro
  bracket := bracket reverse i ri ro
  transfer d r Q all := choose_transfer d r (next (tags Q)) reverse i ri ro Q (next_fresh _) (all _)

end Yulang.I143.C685.SelfResult
