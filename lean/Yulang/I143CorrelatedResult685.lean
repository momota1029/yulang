import Yulang.I143Unattained685

namespace Yulang.I143.C685.CorrelatedResult
open Common (Ty Row rowLe)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T branches probe_exact)
open C681.AdaptiveTags (tags tagAt next next_fresh)
open ArrowShape (E O atStep probe_eq)
open FreshArrow (marked marked_eq)
open Yulang.I143.C684

def family (R : Ty → Ty) (ri ro : Row) (x : Ty) : Ty :=
  .union x (Common.arrow x ri (R x) ro)
def bound (R : Ty → Ty) (ri ro : Row) : Ty :=
  Common.arrow ArrowShape.weak ri (R .bottom) ro

theorem family_at (d : Nat) (R : Ty → Ty) (ri ro : Row) (x : Ty) :
    Common.observeTy (d+1) (family R ri ro x) =
      .union (Common.observeTy (d+1) x)
        (.arrow (Common.observeTy d x) ri (Common.observeTy d (R x)) ro) := rfl

theorem bound_at (d : Nat) (R : Ty → Ty) (ri ro : Row) :
    Common.observeTy (d+1) (bound R ri ro) =
      .arrow (Common.observeTy d ArrowShape.weak) ri (Common.observeTy d (R .bottom)) ro := rfl

private theorem trans_at (r : Nat) {A B C : T}
    (a : ProducerLeAt rowLe r A B) (b : ProducerLeAt rowLe r B C) :
    ProducerLeAt rowLe r A C :=
  (producerLeAt_iff_probe _ _ _).mpr (fun e o h =>
    (producerLeAt_iff_probe _ _ _).mp a e o ((producerLeAt_iff_probe _ _ _).mp b e o h))

theorem lower (R : Ty → Ty) (ri ro : Row) (has : ∀ x, Common.Subtype (R .bottom) (R x)) (x : Ty) :
    Common.Subtype (bound R ri ro) (family R ri ro x) := by
  intro d r
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  cases d with
  | zero =>
    change ProbeAt rowLe r e (.union _ (.arrow .bottom ri .bottom ro)) o at h
    exact ((CommonFinite.probeAt_union r _ _ o).mp h).2
  | succ d =>
    rw [family_at,CommonFinite.probeAt_union] at h
    rw [bound_at]
    rcases h with ⟨outer,w⟩
    cases o with
    | arrowArgument k =>
      cases r with
      | zero => trivial
      | succ r =>
        have arrowShape : ProbeAt rowLe r e (Common.observeTy d x) (.arrowResult .trivial) := by
          rw [probe_eq] at outer ⊢
          exact ArrowShape.argument_shape x e e _ _ (d+1) d _ _ [] k outer
        have le := ArrowShape.weaken x d r e arrowShape
        change atStep (r+1) (e.types k) (Common.observeTy d ArrowShape.weak)
        intro p q t
        exact w p q ((producerLeAt_iff_probe _ _ _).mp le p q t)
    | arrowResult q =>
      rw [probe_eq] at w ⊢
      have z : ProbeAt rowLe r e (Common.observeTy d (R x)) q := by rw [probe_eq]; exact w
      have atLow := (producerLeAt_iff_probe _ _ _).mp (has x d r) e q z
      rw [probe_eq] at atLow
      exact atLow
    | _ => all_goals rw [probe_eq] at w ⊢; exact w

theorem self_mark (R : Ty → Ty) (ri ro : Row) (d r k : Nat) :
    let x := Common.observeTy d (marked k)
    let e : E := ⟨fun _ => x,fun _ => []⟩
    ProbeAt rowLe (r+1) e (Common.observeTy (d+1) (family R ri ro (marked k)))
      (.arrowArgument 0) := by
  dsimp only
  rw [family_at,CommonFinite.probeAt_union]
  refine ⟨?_,fun _ _ z => z⟩
  rw [marked_eq (d+1) k,CommonFinite.probeAt_inter]
  apply Or.inr
  change atStep (r+1) (Common.observeTy d (marked k)) (tagAt d k)
  intro p o h
  rw [marked_eq,CommonFinite.probeAt_inter]
  exact Or.inl h

theorem selected_branch (R : Ty → Ty) (ri ro : Row) (d r : Nat) (Q : T)
    (h : ProducerLeAt rowLe (r+1) Q
      (Common.observeTy (d+1) (family R ri ro (marked (next (tags Q)))))) :
    ∃ B ∈ branches Q, ∀ t ∈ B, ProducerLeAt rowLe r (Common.observeTy d ArrowShape.weak) t := by
  let k := next (tags Q)
  let e : E := ⟨fun _ => Common.observeTy d (marked k),fun _ => []⟩
  have step := (producerLeAt_iff_probe _ _ _).mp h e (.arrowArgument 0) (self_mark R ri ro d r k)
  obtain ⟨B,known,yes⟩ := (probe_exact Q r e 0).mp step
  exact ⟨B,known,fun t mem => FreshArrow.forget d r k t
    (fun m => next_fresh _ (C681.StableTagSupport.branch_support Q B known t mem m)) (yes t mem)⟩

theorem packet (R : Ty → Ty) (ri ro : Row) (d r : Nat) (Q : T)
    (bot : ProducerLeAt rowLe r Q (Common.observeTy d (family R ri ro .bottom)))
    (mark : ProducerLeAt rowLe r Q (Common.observeTy d (family R ri ro (marked (next (tags Q)))))) :
    ProducerLeAt rowLe r Q (Common.observeTy d (bound R ri ro)) := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  cases d with
  | zero =>
    exact (producerLeAt_iff_probe _ _ _).mp bot e o
      ((CommonFinite.probeAt_union _ _ _ _).mpr ⟨CommonFinite.probeAt_bottom _ _,h⟩)
  | succ d =>
    rw [bound_at] at h
    cases o with
    | arrowArgument k =>
      cases r with
      | zero =>
        apply (producerLeAt_iff_probe _ _ _).mp bot e _
        rw [family_at,CommonFinite.probeAt_union]
        exact ⟨by trivial,by trivial⟩
      | succ r =>
        obtain ⟨B,m,all⟩ := selected_branch R ri ro d r Q mark
        have dom : ProducerLeAt rowLe r (e.types k) (Common.observeTy d ArrowShape.weak) :=
          (producerLeAt_iff_probe _ _ _).mpr h
        exact (probe_exact Q r e k).mpr ⟨B,m,fun t yes => trans_at r dom (all t yes)⟩
    | _ =>
      all_goals
        apply (producerLeAt_iff_probe _ _ _).mp bot e _
        rw [family_at,CommonFinite.probeAt_union]
        refine ⟨CommonFinite.probeAt_bottom _ _,?_⟩
        rw [probe_eq] at h ⊢
        exact h

theorem exact_at (R : Ty → Ty) (ri ro : Row) (has : ∀ x, Common.Subtype (R .bottom) (R x))
    (d r : Nat) (Q : T) :
    ProducerLeAt rowLe r Q (Common.observeTy d (bound R ri ro)) ↔
      ∀ x, ProducerLeAt rowLe r Q (Common.observeTy d (family R ri ro x)) :=
  ⟨fun h x => trans_at r h (lower R ri ro has x d r),
   fun all => packet R ri ro d r Q (all _) (all _)⟩

theorem exact_subtype (R : Ty → Ty) (ri ro : Row)
    (has : ∀ x, Common.Subtype (R .bottom) (R x)) (Q : Ty) :
    Common.Subtype Q (bound R ri ro) ↔ ∀ x, Common.Subtype Q (family R ri ro x) :=
  ⟨fun h x => Common.subtype_trans h (lower R ri ro has x),
    fun h d r => (exact_at R ri ro has d r _).mpr (fun x => h x d r)⟩

theorem also_same_result_slot (ri ro : Row) (Q : Ty) :
    Common.Subtype Q (Common.arrow ArrowShape.weak ri .bottom ro) ↔
      ∀ x, Common.Subtype Q (.union x (Common.arrow x ri x ro)) :=
  exact_subtype id ri ro (fun x => CommonEffectTypeNormalisation.bottom_subtype x) Q

theorem no_attainment_if_output_not_full (R : Ty → Ty) (ri ro : Row) (proper : ¬ rowLe ArrowShape.rowAll ro)
    (d r : Nat) (x : Ty) :
    ¬ ProducerLeAt rowLe (r+1) (Common.observeTy (d+1) (family R ri ro x))
      (Common.observeTy (d+1) (bound R ri ro)) := by
  intro h
  let E' : E := ⟨fun _ => Common.observeTy d ArrowShape.weak,fun _ => []⟩
  have takes : ProbeAt rowLe (r+1) E' (Common.observeTy (d+1) (bound R ri ro)) (.arrowArgument 0) :=
    fun _ _ z => z
  have emits : ProbeAt rowLe (r+1) E' (Common.observeTy (d+1) (bound R ri ro)) (.arrowOutputRow ro) :=
    Common.rowLe_refl ro
  have a := (producerLeAt_iff_probe _ _ _).mp h E' _ takes
  have b := (producerLeAt_iff_probe _ _ _).mp h E' _ emits
  rw [family_at, CommonFinite.probeAt_union] at a b
  have stable := Unattained.stable_observation x E' E' (d+1) d (r+1) r ro b.1
  have nope := a.2 E' (.arrowOutputRow ro) stable
  change ProbeAt rowLe r E' (Common.observeTy d ArrowShape.weak) (.arrowOutputRow ro) at nope
  rw [FreshArrow.weak_eq,probe_eq] at nope
  exact proper nope

end Yulang.I143.C685.CorrelatedResult
