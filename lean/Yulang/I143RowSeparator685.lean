import Yulang.I143CorrelatedResult685

namespace Yulang.I143.C685.RowSeparator
open Common (Row Ty Occurrence rowLe rowEmpty)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open ArrowShape (E O rowAll probe_eq)
open C681.Rectangles (T)
open FreshArrow (output)

def inner (R : Row) : Ty := Common.arrow .bottom rowEmpty .top R

def lower (R ri ro : Row) (B : Ty) : Ty := Common.arrow (inner R) ri B ro

theorem inner_obs (d : Nat) (R : Row) :
    Common.observeTy d (inner R) = .arrow .bottom rowEmpty (output d) R := by
  cases d <;> rfl

def support (L : List Occurrence) : Row := fun p => p ∈ L

theorem lower_order (R S ri ro : Row) (B : Ty) :
    Common.Subtype (lower S ri ro B) (lower R ri ro B) ↔ rowLe R S := by
  constructor
  · intro below
    have h := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp below
    exact ((Common.common_arrow_iff _ _ _ _ _ _ _ _).mp h.1).2.2.2
  · intro h
    have inner : Common.Subtype (inner R) (inner S) :=
      (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨Common.subtype_refl _,Common.rowLe_refl _,Common.subtype_refl _,h⟩
    exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
      ⟨inner,Common.rowLe_refl _,Common.subtype_refl _,Common.rowLe_refl _⟩

/-- A failed comparison to one fixed finite domain stays failed when a
finite set of effect occurrences is included. At most one is needed. -/
theorem one_obstruction (d r : Nat) (D : T)
    (bad : ¬ ProducerLeAt rowLe r (Common.observeTy d (inner rowAll)) D) :
    ∃ L : List Occurrence, L.length ≤ 1 ∧ ∀ R : Row, rowLe (support L) R →
      ¬ ProducerLeAt rowLe r (Common.observeTy d (inner R)) D := by
  classical
  have witness : ∃ e o, ProbeAt rowLe r e D o ∧
      ¬ ProbeAt rowLe r e (Common.observeTy d (inner rowAll)) o := by
    apply Classical.byContradiction
    intro n
    apply bad
    apply (producerLeAt_iff_probe _ _ _).mpr
    intro e o h
    apply Classical.byContradiction
    intro nope
    exact n ⟨e,o,h,nope⟩
  obtain ⟨e,o,need,lack⟩ := witness
  cases o with
  | arrowOutputRow wanted =>
    have impossible : ¬ rowLe rowAll wanted := by
      rwa [inner_obs,probe_eq] at lack
    have fails : ∃ p, ¬ wanted p := by
      apply Classical.byContradiction
      intro no
      exact impossible (fun p _ => Classical.byContradiction (fun h => no ⟨p,h⟩))
    obtain ⟨p,k⟩ := fails
    refine ⟨[p],Nat.le_refl _,fun R sub cmp => ?_⟩
    have out := (producerLeAt_iff_probe _ _ _).mp cmp e (.arrowOutputRow wanted) need
    rw [inner_obs,probe_eq] at out
    exact k (out p (sub p List.mem_cons_self))
  | _ =>
    all_goals
      refine ⟨[],by decide,fun R _ cmp => ?_⟩
      have out := (producerLeAt_iff_probe _ _ _).mp cmp e _ need
      rw [inner_obs,probe_eq] at lack out
      exact lack out

/-- A single finite set separates all failing domains in a finite list.
The selection is mathematical; the row predicates need not be computable. -/
theorem collect (d r : Nat) (Ds : List T) :
    ∃ L : List Occurrence, L.length ≤ Ds.length ∧
      ∀ D ∈ Ds, ∀ R : Row, rowLe (support L) R →
        ProducerLeAt rowLe r (Common.observeTy d (inner R)) D →
        ProducerLeAt rowLe r (Common.observeTy d (inner rowAll)) D := by
  classical
  induction Ds with
  | nil => exact ⟨[],Nat.le_refl _,fun D yes => by cases yes⟩
  | cons D Ds ih =>
    obtain ⟨L,len,tail⟩ := ih
    by_cases good : ProducerLeAt rowLe r (Common.observeTy d (inner rowAll)) D
    · refine ⟨L, Nat.le_trans len (Nat.le_succ _),fun Q seen R sub cmp => ?_⟩
      rcases List.mem_cons.mp seen with rfl | inTail
      · exact good
      · exact tail Q inTail R sub cmp
    · obtain ⟨one,small,cut⟩ := one_obstruction d r D good
      refine ⟨one ++ L,?_ ,fun Q seen R sub cmp => ?_⟩
      · rw [List.length_append,List.length_cons]
        omega
      · rcases List.mem_cons.mp seen with rfl | inTail
        · exact False.elim (cut R (fun x mem => sub x (List.mem_append_left _ mem)) cmp)
        · exact tail Q inTail R (fun x mem => sub x (List.mem_append_right _ mem)) cmp

end Yulang.I143.C685.RowSeparator
