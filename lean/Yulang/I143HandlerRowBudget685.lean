import Yulang.I143HandlerFiniteRows685

namespace Yulang.I143.C685.HandlerRowBudget
open Common (Row Occurrence rowLe rowEmpty)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T branches)
open C681.ArgumentProjection (branchMeet observeArrow)
open C681.ResultView (view)
open RowSeparator (support)
open ArrowShape (rowAll)
open HandlerFiniteRows (parameter response outer)

private theorem trans_at (r : Nat) {A B C : T}
    (a : ProducerLeAt rowLe r A B) (b : ProducerLeAt rowLe r B C) : ProducerLeAt rowLe r A C :=
  (producerLeAt_iff_probe _ _ _).mpr (fun e o h =>
    (producerLeAt_iff_probe _ _ _).mp a e o ((producerLeAt_iff_probe _ _ _).mp b e o h))

def domBudget (D : T) : Nat := (branches (view D)).flatten.length

private theorem response_one (d r : Nat) (D : T) :
    ∃ L : List Occurrence, L.length ≤ domBudget D ∧ ∀ R : Row, rowLe (support L) R →
      (ProducerLeAt rowLe r D (Common.observeTy d (response R)) ↔
       ProducerLeAt rowLe r D (Common.observeTy d (response rowAll))) := by
  have full_to (R : Row)
      (p : ProducerLeAt rowLe r D (Common.observeTy d (response rowAll))) :
      ProducerLeAt rowLe r D (Common.observeTy d (response R)) := by
    have pr := (RowSeparator.lower_order R rowAll rowEmpty rowEmpty .bottom).mpr (fun _ _ => trivial)
    have exact : Common.Subtype (response rowAll) (response R) :=
      (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨Common.subtype_refl _,Common.rowLe_refl _,pr,Common.rowLe_refl _⟩
    exact trans_at r p (exact d r)
  cases d with
  | zero => exact ⟨[],Nat.zero_le _,fun _ _ => Iff.rfl⟩
  | succ d =>
    obtain ⟨L,sz,test⟩ := RowTests.one_finite d r (view D) rowEmpty rowEmpty .bottom
    refine ⟨L,sz,fun R includes => ⟨?_,full_to R⟩⟩
    have inner (h : ProducerLeAt rowLe r (view D) (Common.observeTy d (parameter R))) :
        ProducerLeAt rowLe r (view D) (Common.observeTy d (parameter rowAll)) :=
      test.mp (trans_at r h (((RowSeparator.lower_order (support L) R rowEmpty rowEmpty .bottom).mpr includes) d r))
    intro h
    unfold response at h ⊢
    simp only [observeArrow] at h ⊢
    cases r with
    | zero =>
      have x := (C682.NestedEnvelope.target_zero _ _ _ _ _).mp h
      exact (C682.NestedEnvelope.target_zero _ _ _ _ _).mpr ⟨x.1,inner x.2⟩
    | succ r =>
      have x := (C681.ResultView.target_full _ _ _ _ _ _).mp h
      exact (C681.ResultView.target_full _ _ _ _ _ _).mpr ⟨x.1,x.2.1,inner x.2.2⟩

private theorem combined (d r : Nat) (Ds : List T) :
    ∃ L : List Occurrence, L.length ≤ (Ds.map domBudget).sum ∧
      ∀ D ∈ Ds, ∀ R : Row, rowLe (support L) R →
        (ProducerLeAt rowLe r D (Common.observeTy d (response R)) ↔
         ProducerLeAt rowLe r D (Common.observeTy d (response rowAll))) := by
  induction Ds with
  | nil => exact ⟨[],Nat.le_refl _,fun _ bad => by cases bad⟩
  | cons D Ds ih =>
    obtain ⟨first,fsz,h⟩ := response_one d r D
    obtain ⟨rest,rsz,t⟩ := ih
    refine ⟨first ++ rest,?_ ,fun Q hit R covers => ?_⟩
    · rw [List.map_cons,List.sum_cons,List.length_append]
      exact Nat.add_le_add fsz rsz
    · rcases List.mem_cons.mp hit with rfl | tail
      · exact h R (fun x m => covers x (List.mem_append_left _ m))
      · exact t Q tail R (fun x m => covers x (List.mem_append_right _ m))

def budget (Q : T) : Nat := ((branches Q).map (fun C => domBudget (branchMeet C))).sum

theorem counted_cap (key d r : Nat) (Q : T) :
    ∃ L : List Occurrence, L.length ≤ budget Q ∧ ∀ R : Row, rowLe (support L) R →
      (ProducerLeAt rowLe r (Common.observeTy d (outer key R)) Q ↔
       ProducerLeAt rowLe r (Common.observeTy d (outer key rowAll)) Q) := by
  have full_to (R : Row)
      (h : ProducerLeAt rowLe r (Common.observeTy d (outer key rowAll)) Q) :
      ProducerLeAt rowLe r (Common.observeTy d (outer key R)) Q :=
    trans_at r (((HandlerFiniteRows.outer_order key R rowAll).mpr (fun _ _ => trivial)) d r) h
  cases d with
  | zero => exact ⟨[],Nat.zero_le _,fun _ _ => Iff.rfl⟩
  | succ d =>
    cases r with
    | zero =>
      refine ⟨[],Nat.zero_le _,fun R _ => ⟨?_,full_to R⟩⟩
      intro h
      unfold outer at h ⊢
      simp only [observeArrow] at h ⊢
      exact (C681.UnboundedBundles.source_zero _ _ _ _ _).mpr
        ((C681.UnboundedBundles.source_zero _ _ _ _ _).mp h)
    | succ r =>
      obtain ⟨L,len,ready⟩ := combined d r ((branches Q).map branchMeet)
      refine ⟨L,by simpa only [budget,List.map_map,Function.comp_def] using len,
        fun R hR => ⟨?_,full_to R⟩⟩
      intro h
      unfold outer at h ⊢
      simp only [observeArrow] at h ⊢
      have each := (C681.RankPackets.source_arrow _ _ _ _ _ _).mp h
      exact (C681.RankPackets.source_arrow _ _ _ _ _ _).mpr
        ⟨each.1,fun C found =>
          (ready (branchMeet C) (List.mem_map.mpr ⟨C,found,rfl⟩) R hR).mp (each.2.1 C found),
          each.2.2⟩

end Yulang.I143.C685.HandlerRowBudget
