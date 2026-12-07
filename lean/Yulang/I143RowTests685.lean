import Yulang.I143RowSeparator685

namespace Yulang.I143.C685.RowTests
open Common (Occurrence Row Ty rowLe)
open ArrowShape (rowAll)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T branches)
open RowSeparator (support inner lower lower_order)

theorem lower_obs (d : Nat) (R ri ro : Row) (B : Ty) :
    Common.observeTy (d+1) (lower R ri ro B) =
      .arrow (Common.observeTy d (inner R)) ri (Common.observeTy d B) ro := rfl

private theorem trans_at (r : Nat) {A B C : T}
    (a : ProducerLeAt rowLe r A B) (b : ProducerLeAt rowLe r B C) :
    ProducerLeAt rowLe r A C :=
  (producerLeAt_iff_probe _ _ _).mpr (fun e o h =>
    (producerLeAt_iff_probe _ _ _).mp a e o ((producerLeAt_iff_probe _ _ _).mp b e o h))

private theorem all_to (d r : Nat) (Q : T) (ri ro : Row) (B : Ty) (L : List Occurrence)
    (a : ProducerLeAt rowLe r Q (Common.observeTy d (lower rowAll ri ro B))) :
    ProducerLeAt rowLe r Q (Common.observeTy d (lower (support L) ri ro B)) :=
  trans_at r a (((lower_order (support L) rowAll ri ro B).mpr (fun _ _ => trivial)) d r)

/-- One finite row is sufficient, but the chosen occurrences can depend
on the finite producer, observation depth and comparison rank. -/
theorem one_finite (d r : Nat) (Q : T) (ri ro : Row) (B : Ty) :
    ∃ L : List Occurrence, L.length ≤ (branches Q).flatten.length ∧
      (ProducerLeAt rowLe r Q (Common.observeTy d (lower (support L) ri ro B)) ↔
       ProducerLeAt rowLe r Q (Common.observeTy d (lower rowAll ri ro B))) := by
  cases d with
  | zero => exact ⟨[],Nat.zero_le _,Iff.rfl⟩
  | succ d =>
    cases r with
    | zero =>
      refine ⟨[],Nat.zero_le _,fun h => ?_,all_to (d+1) 0 Q ri ro B []⟩
      rw [lower_obs] at h ⊢
      exact (C682.NestedEnvelope.target_zero _ _ _ _ _).mpr
        ((C682.NestedEnvelope.target_zero _ _ _ _ _).mp h)
    | succ r =>
      obtain ⟨L,len,go⟩ := RowSeparator.collect d r (branches Q).flatten
      refine ⟨L,len,fun h => ?_,all_to (d+1) (r+1) Q ri ro B L⟩
      rw [lower_obs] at h ⊢
      have chosen := (C681.ResultView.target_full _ _ _ _ _ _).mp h
      obtain ⟨C,mem,tests⟩ := chosen.2.1
      refine (C681.ResultView.target_full _ _ _ _ _ _).mpr
        ⟨chosen.1,⟨C,mem,fun t mt => ?_⟩,chosen.2.2⟩
      exact go t (List.mem_flatten.mpr ⟨C,mem,mt⟩) (support L) (Common.rowLe_refl _) (tests t mt)

theorem finite_at (d r : Nat) (Q : T) (ri ro : Row) (B : Ty) :
    ProducerLeAt rowLe r Q (Common.observeTy d (lower rowAll ri ro B)) ↔
      ∀ L : List Occurrence, ProducerLeAt rowLe r Q (Common.observeTy d (lower (support L) ri ro B)) := by
  refine ⟨fun h L => all_to d r Q ri ro B L h,?_⟩
  intro all
  obtain ⟨L,_,tests⟩ := one_finite d r Q ri ro B
  exact tests.mp (all L)

theorem finite_exact (Q B : Ty) (ri ro : Row) :
    Common.Subtype Q (lower rowAll ri ro B) ↔
      ∀ L : List Occurrence, Common.Subtype Q (lower (support L) ri ro B) :=
  ⟨fun all L d r => (finite_at d r _ ri ro B).mp (all d r) L,
    fun all d r => (finite_at d r _ ri ro B).mpr (fun L => all L d r)⟩

theorem proper (L : List Occurrence) : ¬ rowLe rowAll (support L) := by
  intro every
  let S := L.map Prod.fst
  let k := C681.AdaptiveTags.next S
  have hit := every (k,[]) trivial
  exact C681.AdaptiveTags.next_fresh S (List.mem_map.mpr ⟨(k,[]),hit,rfl⟩)

theorem no_fixed_menu (menu : List (List Occurrence)) (ri ro : Row) (B : Ty) :
    ∃ Q : Ty, (∀ L ∈ menu, Common.Subtype Q (lower (support L) ri ro B)) ∧
      ¬ Common.Subtype Q (lower rowAll ri ro B) := by
  let L := menu.flatten
  refine ⟨lower (support L) ri ro B,?_,?_⟩
  · intro tests used
    apply (lower_order _ _ _ _ _).mpr
    exact fun p m => List.mem_flatten.mpr ⟨tests,used,m⟩
  · intro cmp
    exact proper L ((lower_order _ _ _ _ _).mp cmp)

theorem existential_too_weak (ri ro : Row) (B : Ty) :
    ∃ Q : Ty, (∃ R, Common.Subtype Q (lower R ri ro B)) ∧
      ¬ Common.Subtype Q (lower rowAll ri ro B) :=
  ⟨lower (support []) ri ro B,⟨support [],Common.subtype_refl _⟩,
    fun h => proper [] ((lower_order _ _ _ _ _).mp h)⟩

end Yulang.I143.C685.RowTests
