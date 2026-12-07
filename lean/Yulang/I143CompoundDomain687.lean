import Yulang.I143ScopedPrincipality687

/-! Exact finite-observation elimination when a repeated local is the first
coordinate of an arrow domain. The domain keeps the pair constructor after
substitution: pair bottom B is not replaced by bare bottom. -/
namespace Yulang.I143.C687.CompoundDomain
open Common (Ty Row Subtype rowLe)
open CommonFinite (ProbeAt MaskedProbeStep ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags next next_fresh)
open C685.ArrowShape (E O atStep probe_eq)

theorem first_retarget (D : T) (e : E) (r : Nat) (m : List Nat) (tag : Nat)
    (fresh : tag ∉ tags D) (yes : MaskedProbeStep rowLe e (atStep r) m D
      (.pairFirst (.variant tag .trivial))) (p : O) :
    MaskedProbeStep rowLe e (atStep r) m D (.pairFirst p) := by
  induction D generalizing m with
  | bottom => trivial
  | pair x y _ _ =>
    change MaskedProbeStep rowLe e (atStep r) [] x (.variant tag .trivial) at yes
    change MaskedProbeStep rowLe e (atStep r) [] x p
    have b : ProducerLeAt rowLe r x .bottom := by
      apply Classical.byContradiction
      intro no
      apply FreshVariantBound.missing_fresh x e r tag no
        (fun t => fresh (List.mem_append_left _ t))
      rwa [probe_eq]
    rw [← probe_eq]
    exact (producerLeAt_iff_probe _ _ _).mp b e p (CommonFinite.probeAt_bottom _ _)
  | union a b ia ib =>
    exact ⟨ia m (fun h => fresh (List.mem_append_left _ h)) yes.1,
      ib m (fun h => fresh (List.mem_append_right _ h)) yes.2⟩
  | inter a b ia ib =>
    exact yes.elim (fun h => Or.inl (ia m (fun k => fresh (List.mem_append_left _ k)) h))
      (fun h => Or.inr (ib m (fun k => fresh (List.mem_append_right _ k)) h))
  | mask x a ih => exact ih (m ++ x) fresh yes
  | _ => contradiction

theorem pair_arg (D B : T) (d r tag : Nat) (fresh : tag ∉ tags D)
    (seen : atStep r D (.pair (Common.observeTy d (.variant tag (.node .top) : Ty)) B)) :
    atStep r D (.pair .bottom B) := by
  cases r with
  | zero => trivial
  | succ r =>
    intro e obs h
    cases obs with
    | pairFirst p =>
      have chosen : ProbeAt rowLe r e (.pair (Common.observeTy d (.variant tag (.node .top) : Ty)) B)
          (.pairFirst (.variant tag .trivial)) := by
        rw [probe_eq]
        cases d <;> exact ⟨rfl,trivial⟩
      have h := seen e _ chosen
      rw [probe_eq] at h ⊢
      exact first_retarget D e r [] tag fresh h p
    | _ =>
      all_goals
        apply seen e _
        rw [probe_eq] at h ⊢
        exact h

def domain (A B : Ty) : Ty := Common.pair A B
def fn (A B C : Ty) (ri ro : Row) : Ty := Common.arrow (domain A B) ri C ro
def cell (A B C : Ty) (ri ro : Row) : Ty := .inter A (fn A B C ri ro)

theorem fn_succ (d : Nat) (A B C : Ty) (ri ro : Row) :
    Common.observeTy (d+1) (fn A B C ri ro) =
      .arrow (Common.observeTy d (domain A B)) ri (Common.observeTy d C) ro := rfl

theorem bounds (A B C : Ty) (ri ro : Row) : Subtype (cell A B C ri ro) (fn .bottom B C ri ro) := by
  have right := ((Common.common_inter_is_meet A (fn A B C ri ro) (cell A B C ri ro)).mp
    (Common.subtype_refl _)).2
  have d : Subtype (domain .bottom B) (domain A B) :=
    (Common.common_pair_iff _ _ _ _).mpr ⟨CommonEffectTypeNormalisation.bottom_subtype _,Common.subtype_refl _⟩
  exact Common.subtype_trans right ((Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
    ⟨d,Common.rowLe_refl _,Common.subtype_refl _,Common.rowLe_refl _⟩)

theorem transfer (B C : Ty) (ri ro : Row) (d r : Nat) (Q : T)
    (all : ∀ A, ProducerLeAt rowLe r (Common.observeTy d (cell A B C ri ro)) Q) :
    ProducerLeAt rowLe r (Common.observeTy d (fn .bottom B C ri ro)) Q := by
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o h
  cases d with
  | zero =>
    have yes := (producerLeAt_iff_probe _ _ _).mp (all .top) e o h
    change ProbeAt rowLe r e (.inter (Common.observeTy 0 (.top : Ty))
      (Common.observeTy 0 (fn .top B C ri ro))) o at yes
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
        (Common.observeTy (d+1) (fn A B C ri ro))) (.arrowArgument k) at yes
      rcases (CommonFinite.probeAt_inter _ _ _ _).mp yes with invalid | focus
      · rw [probe_eq] at invalid; contradiction
      · rw [fn_succ,probe_eq] at focus ⊢
        change atStep r D (Common.observeTy d (domain A B)) at focus
        change atStep r D (Common.observeTy d (domain .bottom B))
        cases d with
        | zero => exact focus
        | succ d =>
          exact pair_arg D (Common.observeTy d B) d r tag (next_fresh (tags D)) focus
    | _ =>
      all_goals
        have yes := (producerLeAt_iff_probe _ _ _).mp (all .top) e _ h
        change ProbeAt rowLe r e (.inter (Common.observeTy (d+1) (.top : Ty))
          (Common.observeTy (d+1) (fn .top B C ri ro))) _ at yes
        rcases (CommonFinite.probeAt_inter _ _ _ _).mp yes with z | f
        · rw [probe_eq] at z ⊢
          first | contradiction | trivial
        · rw [fn_succ,probe_eq] at f ⊢
          exact f

theorem exact_upper (B C : Ty) (ri ro : Row) (d r : Nat) (Q : T) :
    (∀ A, ProducerLeAt rowLe r (Common.observeTy d (cell A B C ri ro)) Q) ↔
      ProducerLeAt rowLe r (Common.observeTy d (fn .bottom B C ri ro)) Q := by
  refine ⟨transfer B C ri ro d r Q,?_⟩
  intro p A
  apply (producerLeAt_iff_probe _ _ _).mpr
  intro e o yes
  exact (producerLeAt_iff_probe _ _ _).mp (bounds A B C ri ro d r) e o
    ((producerLeAt_iff_probe _ _ _).mp p e o yes)

open IndependentResult (write write_self unused)

def envelope {ι : Type} [DecidableEq ι] (j : ι) (B C : (ι → Ty) → Ty) (dB : ∀ e a, B (write e j a) = B e)
    (dC : ∀ e a, C (write e j a) = C e) (ri ro : Row) (U : C684.UniversalEnvelope.Bound ι)
    (value : ∀ e, U.value e = fn .bottom (B e) (C e) ri ro) : C684.UniversalEnvelope.Bound ι where
  value e := cell (e j) (B e) (C e) ri ro
  lower := .bottom
  upper := U.upper
  brackets e := ⟨CommonEffectTypeNormalisation.bottom_subtype _,
    Common.subtype_trans (bounds _ _ _ _ _) (by rw [← value]; exact (U.brackets e).2)⟩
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
      apply transfer (B e) (C e) ri ro d r Q
      intro A
      have h := all (write e j A)
      rwa [write_self,dB,dC] at h

end Yulang.I143.C687.CompoundDomain
