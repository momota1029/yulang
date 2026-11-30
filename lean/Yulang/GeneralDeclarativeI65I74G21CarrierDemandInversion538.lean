import Yulang.GeneralDeclarativeI65I74G21SortedCarrierBlock538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind)
open CommonNominalFullCarrier (Row Ty observeTy nominal argumentAt Subtype Equivalent
  ArgumentEquivalent nominal_regular_invariant_exact)
open CommonNominalSyntax (State Layer graph)

theorem mapped_sorted_edge_observation_is_the_actual_carrier_argument538
    (g : SortedGraph537 n) (edge : Kind × Fin n) (d : Nat) :
    sortedViewEdge538 g d edge = argumentAt d (sortedCarrierEdge538 g edge) := by
  rcases edge with ⟨k,j⟩
  cases k
  · cases d <;> rfl
  · rfl

theorem sorted_carrier_compares_as_its_declared_kind_nominal_application538
    {g : SortedGraph537 n} {i : Fin n} {key children}
    (h : g i = .nominal key children) (d : Nat) :
    observeTy d (sortedCarrier538 g i) =
      observeTy d (nominal key (children.map (sortedCarrierEdge538 g))) := by
  rw [sorted_nominal_observation_exposes_the_ordered_typed_edges538 h]
  simp only [CommonNominalFullCarrier.observe_nominal,List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  exact mapped_sorted_edge_observation_is_the_actual_carrier_argument538 g e d

def CarrierEdgeSame538 (g : SortedGraph537 n) (a b : Kind × Fin n) : Prop :=
  a.1 = b.1 ∧ (a.1 = .value → Equivalent (sortedCarrier538 g a.2) (sortedCarrier538 g b.2))

theorem carrier_edge_comparison_cannot_cross_declared_kinds538
    (g : SortedGraph537 n) (a b : Kind × Fin n) :
    ArgumentEquivalent (sortedCarrierEdge538 g a) (sortedCarrierEdge538 g b) ↔
      CarrierEdgeSame538 g a b := by
  rcases a with ⟨a,x⟩
  rcases b with ⟨b,y⟩
  cases a <;> cases b <;> simp [ArgumentEquivalent,CarrierEdgeSame538,sortedCarrierEdge538]

def CarrierEdgesSame538 (g : SortedGraph537 n) :
    List (Kind × Fin n) → List (Kind × Fin n) → Prop
  | [],[] => True
  | a::xs,b::ys => CarrierEdgeSame538 g a b ∧ CarrierEdgesSame538 g xs ys
  | _,_ => False

theorem indexwise_carrier_edge_equivalence_iff_ordered_pairing538
    (g : SortedGraph537 n) (a b : List (Kind × Fin n)) :
    (a.length = b.length ∧
      ∀ (i : Nat) x y, a[i]? = some x → b[i]? = some y → CarrierEdgeSame538 g x y) ↔
      CarrierEdgesSame538 g a b := by
  induction a generalizing b with
  | nil => cases b <;> simp [CarrierEdgesSame538]
  | cons a as ih =>
    cases b with
    | nil => simp [CarrierEdgesSame538]
    | cons b bs =>
      simp only [CarrierEdgesSame538,List.length_cons,Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨same,all⟩
        refine ⟨all 0 a b rfl rfl,(ih bs).mp ⟨same,?_⟩⟩
        intro i x y ax bys
        exact all (i+1) x y ax bys
      · rintro ⟨first,tail⟩
        obtain ⟨sizes,each⟩ := (ih bs).mpr tail
        refine ⟨sizes,?_⟩
        intro i x y ax bys
        cases i with
        | zero =>
          change some a = some x at ax
          change some b = some y at bys
          cases Option.some.inj ax
          cases Option.some.inj bys
          exact first
        | succ i => exact each i x y ax bys

theorem sorted_nominal_carrier_subtype_exposes_exact_ordered_argument_equivalence538
    {g : SortedGraph537 n} {i j : Fin n} {key other a b}
    (hi : g i = .nominal key a) (hj : g j = .nominal other b) :
    Subtype (sortedCarrier538 g i) (sortedCarrier538 g j) ↔
      key = other ∧ CarrierEdgesSame538 g a b := by
  have rewriteSubtype : Subtype (sortedCarrier538 g i) (sortedCarrier538 g j) ↔
      Subtype (nominal key (a.map (sortedCarrierEdge538 g)))
        (nominal other (b.map (sortedCarrierEdge538 g))) := by
    unfold CommonNominalFullCarrier.Subtype
    simp only [sorted_carrier_compares_as_its_declared_kind_nominal_application538 hi,
      sorted_carrier_compares_as_its_declared_kind_nominal_application538 hj]
  rw [rewriteSubtype, nominal_regular_invariant_exact]
  apply and_congr_right'
  rw [←indexwise_carrier_edge_equivalence_iff_ordered_pairing538]
  simp only [List.length_map, CommonNominalFullCarrier.ArgumentsEquivalent]
  apply and_congr_right'
  constructor
  · intro same k x y hx hy
    apply (carrier_edge_comparison_cannot_cross_declared_kinds538 g x y).mp
    exact same k _ _ (by simp [List.getElem?_map,hx]) (by simp [List.getElem?_map,hy])
  · intro same k x y hx hy
    rw [List.getElem?_map] at hx hy
    obtain ⟨u,hu⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨v,hv⟩ := Option.map_eq_some_iff.mp hy
    rw [←hu.2,←hv.2]
    exact (carrier_edge_comparison_cannot_cross_declared_kinds538 g u v).mpr (same k u v hu.1 hv.1)

theorem distinct_value_bases_never_compare_in_the_full_carrier538 {a b : Inference.Base}
    (comp : Subtype (.base a) (.base b)) : a = b := by
  have atZero := comp 0
  change CommonNominalFullDemand.ProducerLe Common.rowLe (.base a) (.base b) at atZero
  have sees := (CommonNominalFullDemand.producerLe_iff_probe _ _).mp atZero 0
    ⟨fun _ => .bottom,fun _ => []⟩ (.base b) rfl
  cases sees
  rfl

theorem full_carrier_nominal_head_is_not_a_ground_value538
    {g : SortedGraph537 n} {i : Fin n} {key children}
    (h : g i = .nominal key children) (b : Inference.Base) :
    ¬ Subtype (sortedCarrier538 g i) (.base b) := by
  intro comp
  have atZero := comp 0
  rw [sorted_nominal_observation_exposes_the_ordered_typed_edges538 h] at atZero
  have sees := (CommonNominalFullDemand.producerLe_iff_probe _ _).mp atZero 0
    ⟨fun _ => .bottom,fun _ => []⟩ (.base b) rfl
  cases sees

end Yulang.G21OriginalKind535
