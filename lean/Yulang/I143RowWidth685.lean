import Yulang.I143RowTests685

namespace Yulang.I143.C685.RowWidth
open Common (Ty Row Occurrence rowLe)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open ArrowShape (E rowAll)
open C681.Rectangles (branches T)
open RowSeparator (support inner lower lower_order)

def except (p : Occurrence) : Row := fun q => q ≠ p

def bundle (ri ro : Row) (B : Ty) : List Occurrence → Ty
  | [] => .top
  | p::ps => .inter (lower (except p) ri ro B) (bundle ri ro B ps)

theorem project (ri ro : Row) (B : Ty) (L : List Occurrence) (p : Occurrence) (h : p ∈ L) :
    Common.Subtype (bundle ri ro B L) (lower (except p) ri ro B) := by
  induction L with
  | nil => cases h
  | cons q L ih =>
    rcases List.mem_cons.mp h with rfl | yes
    · exact (((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl _)).1)
    · exact Common.subtype_trans (((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl _)).2)
        (ih yes)

private theorem not_at_rank (d r : Nat) (R : Row) (p : Occurrence) (present : R p) :
    ¬ ProducerLeAt rowLe r (Common.observeTy d (inner R)) (Common.observeTy d (inner (except p))) := by
  intro h
  let e : E := ⟨fun _ => .top,fun _ => []⟩
  have seen : ProbeAt rowLe r e (Common.observeTy d (inner (except p))) (.arrowOutputRow (except p)) := by
    rw [RowSeparator.inner_obs,ArrowShape.probe_eq]
    exact Common.rowLe_refl _
  have got := (producerLeAt_iff_probe _ _ _).mp h e _ seen
  rw [RowSeparator.inner_obs,ArrowShape.probe_eq] at got
  exact (got p present) rfl

def env (d : Nat) (R : Row) : E :=
  ⟨fun _ => Common.observeTy d (inner R),fun _ => []⟩

theorem sees_iff (ri ro R : Row) (B : Ty) (L : List Occurrence) (d r : Nat) :
    ProbeAt rowLe (r+1) (env d R) (Common.observeTy (d+1) (bundle ri ro B L)) (.arrowArgument 0) ↔
      ∃ p ∈ L, ¬ R p := by
  induction L with
  | nil =>
    change False ↔ ∃ p : Occurrence, p ∈ [] ∧ ¬ R p
    simp
  | cons p L ih =>
    change ProbeAt rowLe (r+1) (env d R)
      (.inter (Common.observeTy (d+1) (lower (except p) ri ro B))
        (Common.observeTy (d+1) (bundle ri ro B L))) (.arrowArgument 0) ↔ _
    rw [CommonFinite.probeAt_inter,ih,RowTests.lower_obs]
    have hp : ProbeAt rowLe (r+1) (env d R)
        (.arrow (Common.observeTy d (inner (except p))) ri (Common.observeTy d B) ro)
        (.arrowArgument 0) ↔ ¬ R p := by
      constructor
      · intro passes yes
        exact not_at_rank d r R p yes ((producerLeAt_iff_probe _ _ _).mpr passes)
      · intro no
        have rows : rowLe R (except p) := fun q yes eq => no (eq ▸ yes)
        have h : Common.Subtype (inner R) (inner (except p)) := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
          ⟨Common.subtype_refl .bottom,Common.rowLe_refl _,Common.subtype_refl .top,rows⟩
        exact (producerLeAt_iff_probe _ _ _).mp (h d r)
    rw [hp]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨q,m,fail⟩)
      · exact ⟨p,Or.inl rfl,h⟩
      · exact ⟨q,Or.inr m,fail⟩
    · rintro ⟨q,(rfl | mem),fail⟩
      · exact Or.inl fail
      · exact Or.inr ⟨q,mem,fail⟩

theorem exact_at (ri ro R : Row) (B : Ty) (L : List Occurrence) (d r : Nat) :
    ProducerLeAt rowLe (r+1) (Common.observeTy (d+1) (bundle ri ro B L))
        (Common.observeTy (d+1) (lower R ri ro B)) ↔
      ∃ p ∈ L, ¬ R p := by
  constructor
  · intro h
    have seen : ProbeAt rowLe (r+1) (env d R)
        (Common.observeTy (d+1) (lower R ri ro B)) (.arrowArgument 0) :=
      fun _ _ z => z
    exact (sees_iff ri ro R B L d r).mp ((producerLeAt_iff_probe _ _ _).mp h _ _ seen)
  · rintro ⟨p,mem,no⟩
    have cap : rowLe R (except p) := fun q seen eq => no (eq ▸ seen)
    exact (Common.subtype_trans (project ri ro B L p mem) ((lower_order _ _ _ _ _).mpr cap)) (d+1) (r+1)

theorem full_fails (ri ro : Row) (B : Ty) (L : List Occurrence) (d r : Nat) :
    ¬ ProducerLeAt rowLe (r+1) (Common.observeTy (d+1) (bundle ri ro B L))
      (Common.observeTy (d+1) (lower rowAll ri ro B)) := by
  intro ok
  obtain ⟨p,_,no⟩ := (exact_at ri ro rowAll B L d r).mp ok
  exact no trivial

theorem sharp_width (ri ro : Row) (B : Ty) (L selected : List Occurrence) (d r : Nat)
    (distinct : L.Nodup)
    (separates : ¬ ProducerLeAt rowLe (r+1) (Common.observeTy (d+1) (bundle ri ro B L))
      (Common.observeTy (d+1) (lower (support selected) ri ro B))) :
    L.length ≤ selected.length := by
  classical
  apply distinct.length_le_of_subset
  intro p hit
  apply Classical.byContradiction
  intro no
  exact separates ((exact_at ri ro (support selected) B L d r).mpr ⟨p,hit,no⟩)

theorem own_support_separates (ri ro : Row) (B : Ty) (L : List Occurrence) (d r : Nat) :
    ¬ ProducerLeAt rowLe (r+1) (Common.observeTy (d+1) (bundle ri ro B L))
      (Common.observeTy (d+1) (lower (support L) ri ro B)) := by
  intro valid
  obtain ⟨_,yes,no⟩ := (exact_at ri ro (support L) B L d r).mp valid
  exact no yes

theorem branch_count (ri ro : Row) (B : Ty) (L : List Occurrence) (d : Nat) :
    (branches (Common.observeTy (d+1) (bundle ri ro B L))).flatten.length = L.length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change (_ :: (branches (Common.observeTy (d+1) (bundle ri ro B L))).flatten).length = _
    simpa only [List.length_cons] using congrArg Nat.succ ih

end Yulang.I143.C685.RowWidth
