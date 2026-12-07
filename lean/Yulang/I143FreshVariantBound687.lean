import Yulang.I143FiniteConflictBudget686

/-! A fresh variant separates a non-bottom finite observed type.
This gives an exact correlated family bound without a polarity. -/
namespace Yulang.I143.C687.FreshVariantBound
open Common (Ty Row Subtype rowLe)
open CommonFinite (ProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags next next_fresh)
open C685.ArrowShape (E O atStep probe_eq)
open C685.DeliverDecision (bottomLike)

private theorem tag_or_bottom (D : T) (e : E) (a : T → T → Prop) (m : List Nat) (k : Nat)
    (seen : MaskedProbeStep rowLe e a m D (.variant k .trivial)) :
    bottomLike D = true ∨ k ∈ tags D := by
  induction D generalizing m with
  | bottom => exact Or.inl rfl
  | union l r il ir =>
    rcases il m seen.1 with lb | lt
    · rcases ir m seen.2 with rb | rt
      · exact Or.inl (by simp [bottomLike,lb,rb])
      · exact Or.inr (List.mem_append_right _ rt)
    · exact Or.inr (List.mem_append_left _ lt)
  | inter l r il ir =>
    rcases seen with sl | sr
    · rcases il m sl with lb | lt
      · exact Or.inl (by simp [bottomLike,lb])
      · exact Or.inr (List.mem_append_left _ lt)
    · rcases ir m sr with rb | rt
      · exact Or.inl (by simp [bottomLike,rb])
      · exact Or.inr (List.mem_append_right _ rt)
  | mask hidden t ih => exact ih (m ++ hidden) seen
  | variant l t => exact Or.inr (seen.1 ▸ List.mem_cons_self)
  | _ => contradiction

theorem missing_fresh (D : T) (e : E) (r : Nat) (k : Nat)
    (notBottom : ¬ ProducerLeAt rowLe r D .bottom) (fresh : k ∉ tags D) :
    ¬ ProbeAt rowLe r e D (.variant k .trivial) := by
  rw [probe_eq]
  intro seen
  rcases tag_or_bottom D e _ [] k seen with below | tagsFound
  · exact notBottom ((C686.RootExtrema.bottom_exact D r).mpr below)
  · exact fresh tagsFound

def cell (A B : Ty) (ri ro : Row) : Ty := .inter A (Common.arrow A ri B ro)
def upper (B : Ty) (ri ro : Row) : Ty := Common.arrow .bottom ri B ro

theorem brackets (A B : Ty) (ri ro : Row) : Subtype (cell A B ri ro) (upper B ri ro) := by
  have pr := (Common.common_inter_is_meet A (Common.arrow A ri B ro) (cell A B ri ro)).mp (Common.subtype_refl _)
  have variance := (Common.common_arrow_iff A .bottom B B ri ri ro ro).mpr
    ⟨CommonEffectTypeNormalisation.bottom_subtype _,Common.rowLe_refl _,Common.subtype_refl _,Common.rowLe_refl _⟩
  exact Common.subtype_trans pr.2 variance

theorem observe_cell (A B : Ty) (ri ro : Row) (d : Nat) :
    Common.observeTy (d+1) (cell A B ri ro) =
      .inter (Common.observeTy (d+1) A) (.arrow (Common.observeTy d A) ri (Common.observeTy d B) ro) := rfl

theorem observe_upper (B : Ty) (ri ro : Row) (d : Nat) :
    Common.observeTy (d+1) (upper B ri ro) =
      .arrow .bottom ri (Common.observeTy d B) ro := rfl

/-- The all-A quantifier is over Common types, not arbitrary synthetic
probe sets. The separating value has an ordinary fresh variant type. -/
theorem transfer (B : Ty) (ri ro : Row) (d r : Nat) (Q : T)
    (all : ∀ A, ProducerLeAt rowLe r (Common.observeTy d (cell A B ri ro)) Q) :
    ProducerLeAt rowLe r (Common.observeTy d (upper B ri ro)) Q := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  cases d with
  | zero =>
    have yes := (producerLeAt_iff_probe _ _ _).mp (all .top) e o h
    change ProbeAt rowLe r e (.inter .top (.arrow .bottom ri .bottom ro) : T) o at yes
    rcases (CommonFinite.probeAt_inter _ _ _ _).mp yes with t | arrow
    · rw [probe_eq] at t ⊢
      cases o <;> first | contradiction | trivial
    · exact arrow
  | succ d =>
    cases o with
    | arrowArgument k =>
      cases r with
      | zero => trivial
      | succ r =>
        rw [observe_upper,probe_eq]
        change ∀ (q : E) (p : O), ProbeAt rowLe r q .bottom p → ProbeAt rowLe r q (e.types k) p
        intro q p _
        apply Classical.byContradiction
        intro notSeen
        let D := e.types k
        have notBottom : ¬ ProducerLeAt rowLe r D .bottom := by
          intro bd
          exact notSeen ((producerLeAt_iff_probe _ _ _).mp bd q p (CommonFinite.probeAt_bottom _ _))
        let k' := next (tags D)
        let A : Ty := .variant k' (.node .top)
        have test := (producerLeAt_iff_probe _ _ _).mp (all A) e (.arrowArgument k) h
        rw [observe_cell,CommonFinite.probeAt_inter] at test
        rcases test with own | arrow
        · rw [probe_eq] at own
          cases d <;> contradiction
        · rw [probe_eq] at arrow
          change atStep (r+1) D (Common.observeTy d A) at arrow
          have label : ProbeAt rowLe r q (Common.observeTy d A) (.variant k' .trivial) := by
            cases d <;> cases r <;> exact ⟨rfl,trivial⟩
          exact (missing_fresh D q r k' notBottom (next_fresh (tags D))) (arrow q _ label)
    | _ =>
      all_goals
        have y := (producerLeAt_iff_probe _ _ _).mp (all .top) e _ h
        rw [observe_cell,CommonFinite.probeAt_inter] at y
        rw [observe_upper,probe_eq]
        rcases y with topCase | arrow
        · rw [probe_eq] at topCase
          first | contradiction | trivial
        · rw [probe_eq] at arrow
          exact arrow

theorem exact_upper (B : Ty) (ri ro : Row) (d r : Nat) (Q : T) :
    (∀ A, ProducerLeAt rowLe r (Common.observeTy d (cell A B ri ro)) Q) ↔
      ProducerLeAt rowLe r (Common.observeTy d (upper B ri ro)) Q := by
  refine ⟨transfer B ri ro d r Q,?_⟩
  intro cmp A
  exact (producerLeAt_iff_probe _ _ _).mpr (fun e o p =>
    (producerLeAt_iff_probe _ _ _).mp (brackets A B ri ro d r) e o
      ((producerLeAt_iff_probe _ _ _).mp cmp e o p))

theorem exact_lower (B : Ty) (ri ro : Row) (d r : Nat) (Q : T) :
    (∀ A, ProducerLeAt rowLe r Q (Common.observeTy d (cell A B ri ro))) ↔
      ProducerLeAt rowLe r Q (.bottom : T) := by
  constructor
  · intro all
    exact (producerLeAt_iff_probe _ _ _).mpr (fun e o _ =>
      (producerLeAt_iff_probe _ _ _).mp (all .bottom) e o
        ((CommonFinite.probeAt_inter _ _ _ _).mpr (Or.inl (CommonFinite.probeAt_bottom _ _))))
  · intro cmp A
    exact (producerLeAt_iff_probe _ _ _).mpr (fun e o _ =>
      (producerLeAt_iff_probe _ _ _).mp cmp e o (CommonFinite.probeAt_bottom _ _))

end Yulang.I143.C687.FreshVariantBound
