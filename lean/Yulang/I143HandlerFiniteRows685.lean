import Yulang.I143NestedPoleBarrier685

namespace Yulang.I143.C685.HandlerFiniteRows
open Common (Ty Row Occurrence rowLe rowEmpty)
open CommonFinite (ProducerLeAt)
open C681.Rectangles (T)
open RowSeparator (support)
open ArrowShape (rowAll)
open C681.ArgumentProjection (observeArrow)
open C680.FreeAxisFamily (unitTy row)
open Yulang.I143.C682
open Yulang.I142.C677 (Declarative)

def parameter (R : Row) : Ty := RowSeparator.lower R rowEmpty rowEmpty .bottom

def response (R : Row) : Ty :=
  Common.arrow (NestedEnvelope.extreme true HandlerExact.anchor) rowEmpty (parameter R) rowEmpty

def outer (key : Nat) (R : Row) : Ty :=
  Common.arrow (response R) rowEmpty unitTy (row key)

theorem outer_full (key : Nat) : outer key rowAll = (HandlerExact.least key).1 := rfl

theorem outer_order (key : Nat) (R S : Row) :
    Common.Subtype (outer key R) (outer key S) ↔ rowLe R S := by
  constructor
  · intro h
    have a := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp h
    have b := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp a.1
    exact (RowSeparator.lower_order R S _ _ _).mp b.2.2.1
  · intro h
    have short := (RowSeparator.lower_order R S rowEmpty rowEmpty .bottom).mpr h
    have resp : Common.Subtype (response S) (response R) :=
      (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨Common.subtype_refl _,Common.rowLe_refl _,short,Common.rowLe_refl _⟩
    exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
      ⟨resp,Common.rowLe_refl _,Common.subtype_refl _,Common.rowLe_refl _⟩

private theorem response_lower (d r : Nat) (Q : T)
    (all : ∀ L : List Occurrence, ProducerLeAt rowLe r Q (Common.observeTy d (response (support L)))) :
    ProducerLeAt rowLe r Q (Common.observeTy d (response rowAll)) := by
  unfold response at all ⊢
  cases d with
  | zero => exact all []
  | succ d =>
    simp only [observeArrow] at all ⊢
    cases r with
    | zero =>
      have each L := (C682.NestedEnvelope.target_zero _ _ _ _ _).mp (all L)
      exact (C682.NestedEnvelope.target_zero _ _ _ _ _).mpr
        ⟨(each []).1,(RowTests.finite_at d 0 _ rowEmpty rowEmpty .bottom).mpr (fun L => (each L).2)⟩
    | succ r =>
      have each L := (C681.ResultView.target_full _ _ _ _ _ _).mp (all L)
      exact (C681.ResultView.target_full _ _ _ _ _ _).mpr
        ⟨(each []).1,(each []).2.1,
          (RowTests.finite_at d (r+1) _ rowEmpty rowEmpty .bottom).mpr (fun L => (each L).2.2)⟩

theorem finite_at (key d r : Nat) (Q : T)
    (all : ∀ L : List Occurrence, ProducerLeAt rowLe r (Common.observeTy d (outer key (support L))) Q) :
    ProducerLeAt rowLe r (Common.observeTy d (outer key rowAll)) Q := by
  unfold outer at all ⊢
  cases d with
  | zero => exact all []
  | succ d =>
    simp only [observeArrow] at all ⊢
    cases r with
    | zero =>
      exact (C681.UnboundedBundles.source_zero _ _ _ _ _).mpr
        ((C681.UnboundedBundles.source_zero _ _ _ _ _).mp (all []))
    | succ r =>
      have each L := (C681.RankPackets.source_arrow r _ _ _ _ _).mp (all L)
      exact (C681.RankPackets.source_arrow r _ _ _ _ _).mpr
        ⟨(each []).1,fun xs mem => response_lower d r _ (fun L => (each L).2.1 xs mem),
          (each []).2.2⟩

theorem finite_iff (key : Nat) (out : CommonEffectRequestGeneration.Computation) :
    Declarative (Actual.input key HandlerExact.authored) out ↔
      ∀ L : List Occurrence, Common.Subtype (outer key (support L)) out.1 := by
  refine (HandlerExact.least_exact key out).trans ?_
  change Common.Subtype (outer key rowAll) out.1 ∧ Common.rowLe rowEmpty out.2 ↔ _
  constructor
  · intro has L
    exact Common.subtype_trans ((outer_order key _ _).mpr (fun _ _ => trivial)) has.1
  · intro all
    exact ⟨fun d r => finite_at key d r _ (fun L => all L d r),Common.rowEmpty_le _⟩

theorem no_fixed_menu (key : Nat) (menu : List (List Occurrence)) :
    ∃ out : CommonEffectRequestGeneration.Computation,
      (∀ L ∈ menu, Common.Subtype (outer key (support L)) out.1) ∧
        ¬ Declarative (Actual.input key HandlerExact.authored) out := by
  let selected := menu.flatten
  let out : CommonEffectRequestGeneration.Computation := (outer key (support selected),rowEmpty)
  refine ⟨out,?_,?_⟩
  · intro tests used
    exact (outer_order key _ _).mpr (fun p yes => List.mem_flatten.mpr ⟨tests,used,yes⟩)
  · intro typed
    have least := (HandlerExact.least_exact key out).mp typed
    exact RowTests.proper selected ((outer_order key _ _).mp least.1)

theorem finite_at_iff (key d r : Nat) (Q : T) :
    ProducerLeAt rowLe r (Common.observeTy d (outer key rowAll)) Q ↔
      ∀ L : List Occurrence, ProducerLeAt rowLe r (Common.observeTy d (outer key (support L))) Q := by
  constructor
  · intro full L
    have p := (outer_order key (support L) rowAll).mpr (fun _ _ => trivial)
    exact (CommonFinite.producerLeAt_iff_probe _ _ _).mpr (fun e o seen =>
      (CommonFinite.producerLeAt_iff_probe _ _ _).mp (p d r) e o
        ((CommonFinite.producerLeAt_iff_probe _ _ _).mp full e o seen))
  · exact finite_at key d r Q

/-- The finite row test can be replaced by any row containing the selected
occurrences. No single finite list independent of Q is promised. -/
theorem adaptive_cap (key d r : Nat) (Q : T) :
    ∃ L : List Occurrence, ∀ R : Row, rowLe (support L) R →
      (ProducerLeAt rowLe r (Common.observeTy d (outer key R)) Q ↔
       ProducerLeAt rowLe r (Common.observeTy d (outer key rowAll)) Q) := by
  classical
  let goal := ProducerLeAt rowLe r (Common.observeTy d (outer key rowAll)) Q
  have descend (R S : Row) (h : rowLe R S)
      (check : ProducerLeAt rowLe r (Common.observeTy d (outer key S)) Q) :
      ProducerLeAt rowLe r (Common.observeTy d (outer key R)) Q :=
    (CommonFinite.producerLeAt_iff_probe _ _ _).mpr (fun e o seen =>
      (CommonFinite.producerLeAt_iff_probe _ _ _).mp (((outer_order key _ _).mpr h) d r) e o
        ((CommonFinite.producerLeAt_iff_probe _ _ _).mp check e o seen))
  by_cases full : goal
  · exact ⟨[],fun R _ => ⟨fun _ => full,descend R rowAll (fun _ _ => trivial)⟩⟩
  · have select : ∃ L : List Occurrence,
        ¬ ProducerLeAt rowLe r (Common.observeTy d (outer key (support L))) Q := by
      apply Classical.byContradiction
      intro notSelected
      exact full (finite_at key d r Q (fun L => Classical.byContradiction (fun no => notSelected ⟨L,no⟩)))
    obtain ⟨L,no⟩ := select
    exact ⟨L,fun R covers => ⟨fun yes => False.elim (no (descend _ R covers yes)),
      fun impossible => False.elim (full impossible)⟩⟩

end Yulang.I143.C685.HandlerFiniteRows
