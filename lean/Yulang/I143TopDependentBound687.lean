import Yulang.I143MixedResume687

/-! Independence is not necessary when the chosen top replacement
dominates the result. The variant witness checks an argument without
making any assumption on the result at that fresh variant. -/
namespace Yulang.I143.C687.TopDependentBound
open Common (Ty Row Subtype rowLe)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags next next_fresh)
open C685.ArrowShape (E O atStep probe_eq)
open C684.UniversalEnvelope (Bound)
open FreshVariantBound (cell upper observe_cell observe_upper missing_fresh)
open IndependentResult (write write_self upper_mono transfer_arrow)

theorem transfer (Result : Ty → Ty) (ri ro : Row) (d r : Nat) (Q : T)
    (all : ∀ A, ProducerLeAt rowLe r (Common.observeTy d (cell A (Result A) ri ro)) Q) :
    ProducerLeAt rowLe r (Common.observeTy d (upper (Result .top) ri ro)) Q := by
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

variable {ι : Type}

def bound [DecidableEq ι] (j : ι) (R : (ι → Ty) → Ty) (B : Bound ι)
    (chooses : ∀ e, R (write e j .top) = B.value e)
    (dominates : ∀ e, Subtype (R e) (B.value e)) (ri ro : Row) : Bound ι where
  value e := cell (e j) (R e) ri ro
  lower := .bottom
  upper := upper B.upper ri ro
  brackets e := ⟨CommonEffectTypeNormalisation.bottom_subtype _,
    Common.subtype_trans (FreshVariantBound.brackets _ _ _ _)
      (upper_mono _ _ _ _ (Common.subtype_trans (dominates e) (B.brackets e).2))⟩
  transfer d r Q := by
    constructor
    · intro all
      let e : ι → Ty := fun _ => .bottom
      apply (producerLeAt_iff_probe _ _ _).mpr
      intro env obs _
      exact (producerLeAt_iff_probe _ _ _).mp (all e) env obs
        ((CommonFinite.probeAt_inter _ _ _ _).mpr (Or.inl (CommonFinite.probeAt_bottom _ _)))
    · intro all
      apply transfer_arrow B ri ro d r Q
      intro e
      rw [← chooses e]
      apply transfer (fun A => R (write e j A)) ri ro d r Q
      intro A
      have take := all (write e j A)
      rwa [write_self] at take

theorem exact_upper [DecidableEq ι] (j : ι) (R : (ι → Ty) → Ty) (B : Bound ι)
    (chooses : ∀ e, R (write e j .top) = B.value e) (dominates : ∀ e, Subtype (R e) (B.value e))
    (ri ro : Row) (Q : Ty) :
    (∀ e, Subtype (cell (e j) (R e) ri ro) Q) ↔ Subtype (upper B.upper ri ro) Q :=
  (bound j R B chooses dominates ri ro).upper_exact Q

end Yulang.I143.C687.TopDependentBound
