import Yulang.GeneralDeclarativeI65I74G21CarrierBackedNativeReplay538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonNominalFullCarrier (Ty nominal Subtype Equivalent subtype_trans
  nominal_regular_invariant_exact)
open GeneralNominalCommonBridge (Assignment)
open GeneralDeclarativeHead320 (Equation environment Models)
open GeneralNominalCenteredHeadMatExpressions (Expr value values)
open GeneralNominalMaterialization (Mode)

theorem all_value_nominal_demand_cannot_discharge_a_typed_row_at_the_same_ordinal538
    (g : SortedGraph537 n) (key other : Nat) (raw : List Ty)
    (typed : List (CommonDeclaredNominalInspection.Kind × Fin n))
    {ord : Nat} {target : Fin n}
    (row : typed[ord]? = some (.row,target)) :
    ¬ Subtype (nominal key (raw.map Sum.inl)) (nominal other (typed.map (sortedCarrierEdge538 g))) := by
  intro contra
  obtain ⟨_,len,each⟩ := (nominal_regular_invariant_exact _ _ _ _).mp contra
  have inbound := ((List.getElem?_eq_some_iff.mp row).1)
  have actual : ord < raw.length := by simpa only [List.length_map] using (show ord < (raw.map Sum.inl : List CommonNominalFullCarrier.Argument).length from by
    rw [len,List.length_map]; exact inbound)
  have lhs : (raw.map Sum.inl : List CommonNominalFullCarrier.Argument)[ord]? =
      some (.inl raw[ord]) := by simp [List.getElem?_map,List.getElem?_eq_getElem actual]
  have rhs : (typed.map (sortedCarrierEdge538 g))[ord]? =
      some (.inr Common.rowEmpty) := by simp [List.getElem?_map,row,sortedCarrierEdge538]
  exact each ord _ _ lhs rhs

theorem ordinary_nominal_equation_model_cannot_equal_a_kind_preserving_carrier_with_a_row538
    {g : SortedGraph537 n} {i : Fin n} {key typed}
    (cell : g i = .nominal key typed) {ord : Nat} {target : Fin n}
    (row : typed[ord]? = some (.row,target))
    {raw : Raw537} {name rawKey : Nat} {children : List Expr} (m : Assignment)
    (known : (⟨name,.nominal rawKey children⟩ : Equation) ∈ raw.equations)
    (fits : Models raw m) :
    ¬ Equivalent (m name).1 (sortedCarrier538 g i) := by
  intro wrong
  have source := fits.2 _ known
  have order := subtype_trans source.2 wrong.1
  have adapted : Subtype (nominal rawKey ((values (environment m) .actual children).map Sum.inl))
       (nominal key (typed.map (sortedCarrierEdge538 g))) := by
    intro d
    have h := order d
    change CommonNominalFullDemand.ProducerLe Common.rowLe
      (CommonNominalFullCarrier.observeTy d (nominal rawKey ((values (environment m) .actual children).map Sum.inl)))
      (CommonNominalFullCarrier.observeTy d (sortedCarrier538 g i)) at h
    rwa [sorted_carrier_compares_as_its_declared_kind_nominal_application538 cell] at h
  exact all_value_nominal_demand_cannot_discharge_a_typed_row_at_the_same_ordinal538 g rawKey key _ typed row adapted

end Yulang.G21OriginalKind535
