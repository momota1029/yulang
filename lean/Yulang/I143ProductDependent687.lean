import Yulang.I143CycleEntry687

/-! A positive result may share the local used in a product domain.
The test of a negative argument follows one product path, whereas the
result observation can instead choose the local at the top endpoint. -/
namespace Yulang.I143.C687.ProductDependent
open Common (Ty Row Subtype rowLe)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags next next_fresh)
open C685.ArrowShape (E O atStep probe_eq)
open ProductDomain (Shape fill fn cell fn_succ argument)
open IndependentResult (write write_self)
theorem transfer (B : Shape) (Result : Ty → Ty) (ri ro : Row) (d r : Nat) (Q : T)
    (all : ∀ A, ProducerLeAt rowLe r (Common.observeTy d (cell A B (Result A) ri ro)) Q) :
    ProducerLeAt rowLe r (Common.observeTy d (fn .bottom B (Result .top) ri ro)) Q := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  cases d with
  | zero =>
    have yes := (producerLeAt_iff_probe _ _ _).mp (all .top) e o h
    change ProbeAt rowLe r e (.inter (Common.observeTy 0 (.top : Ty))
      (Common.observeTy 0 (fn .top B (Result .top) ri ro))) o at yes
    rcases (CommonFinite.probeAt_inter _ _ _ _).mp yes with z | f
    · rw [probe_eq] at z ⊢
      cases o <;> first | contradiction | trivial
    · exact f
  | succ d =>
    cases o with
    | arrowArgument k =>
      let D := e.types k
      let tag := next (tags D)
      let A : Ty := .variant tag (.node .top)
      have yes := (producerLeAt_iff_probe _ _ _).mp (all A) e (.arrowArgument k) h
      change ProbeAt rowLe r e (.inter (Common.observeTy (d+1) A)
        (Common.observeTy (d+1) (fn A B (Result A) ri ro))) (.arrowArgument k) at yes
      rcases (CommonFinite.probeAt_inter _ _ _ _).mp yes with invalid | focus
      · rw [probe_eq] at invalid; contradiction
      · rw [fn_succ,probe_eq] at focus ⊢
        change atStep r D (Common.observeTy d (fill A B)) at focus
        change atStep r D (Common.observeTy d (fill .bottom B))
        exact argument B D d r tag (next_fresh (tags D)) focus
    | _ =>
      all_goals
        have yes := (producerLeAt_iff_probe _ _ _).mp (all .top) e _ h
        change ProbeAt rowLe r e (.inter (Common.observeTy (d+1) (.top : Ty))
          (Common.observeTy (d+1) (fn .top B (Result .top) ri ro))) _ at yes
        rcases (CommonFinite.probeAt_inter _ _ _ _).mp yes with z | f
        · rw [probe_eq] at z ⊢
          first | contradiction | trivial
        · rw [fn_succ,probe_eq] at f ⊢
          exact f


def envelope {ι : Type} [DecidableEq ι] (j : ι) (B : (ι → Ty) → Shape) (R : (ι → Ty) → Ty)
    (dB : ∀ e a, B (write e j a) = B e)
    (dC : ∀ e, Subtype (R e) (R (write e j .top)))
    (ri ro : Row) (U : C684.UniversalEnvelope.Bound ι)
    (value : ∀ e, U.value e = fn .bottom (B e) (R (write e j .top)) ri ro) :
    C684.UniversalEnvelope.Bound ι where
  value e := cell (e j) (B e) (R e) ri ro
  lower := .bottom
  upper := U.upper
  brackets e := by
    refine ⟨CommonEffectTypeNormalisation.bottom_subtype _,?_⟩
    refine Common.subtype_trans (ProductDomain.bounds _ _ _ _ _) ?_
    have widened : Subtype (fn .bottom (B e) (R e) ri ro) (fn .bottom (B e) (R (write e j .top)) ri ro) :=
      (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨Common.subtype_refl _,Common.rowLe_refl _,dC e,Common.rowLe_refl _⟩
    exact Common.subtype_trans widened (by rw [← value]; exact (U.brackets e).2)
  transfer d r Q := by
    constructor
    · intro all
      let e : ι → Ty := fun _ => .bottom
      apply (producerLeAt_iff_probe _ _ _).mpr
      intro q o _
      exact (producerLeAt_iff_probe _ _ _).mp (all e) q o
        ((CommonFinite.probeAt_inter _ _ _ _).mpr (Or.inl (CommonFinite.probeAt_bottom _ _)))
    · intro all
      apply (U.transfer d r Q).2
      intro e
      rw [value]
      apply transfer (B e) (fun A => R (write e j A)) ri ro d r Q
      intro A
      have h := all (write e j A)
      rwa [write_self,dB] at h

end Yulang.I143.C687.ProductDependent
