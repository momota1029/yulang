import Yulang.GeneralDeclarativeI65I74G21MixedFitBridgeFixture538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind)
open CommonNominalFullCarrier (Row Ty Argument Equivalent nominal)
open CommonNominalFullCarrier (observeTy subtype_refl subtype_trans)

structure TypedVertexModel538 (n : Nat) where
  values : Fin n → Ty
  effects : Fin n → Row

def typedModelEdge538 (m : TypedVertexModel538 n) : Kind × Fin n → Argument
  | (.value,j) => .inl (m.values j)
  | (.row,j) => .inr (m.effects j)

def TypedGuardedFits538 (g : SortedGraph537 n) (m : TypedVertexModel538 n) : Prop :=
  ∀ i, match g i with
  | .unresolved _ => False
  | .ground (.valueBase b) => Equivalent (m.values i) (.base b)
  | .ground .emptyEffect => m.effects i = Common.rowEmpty
  | .nominal key children => Equivalent (m.values i) (nominal key (children.map (typedModelEdge538 m)))

def canonicalTypedModel538 (g : SortedGraph537 n) : TypedVertexModel538 n :=
  ⟨sortedCarrier538 g,fun _ => Common.rowEmpty⟩

theorem canonical_typed_model_reads_each_edge_with_its_declared_kind538
    (g : SortedGraph537 n) (e : Kind × Fin n) :
    typedModelEdge538 (canonicalTypedModel538 g) e = sortedCarrierEdge538 g e := by
  rcases e with ⟨k,i⟩
  cases k <;> rfl

theorem carrier_equality_follows_from_identical_observations538
    {x y : Ty} (equal : ∀ d, observeTy d x = observeTy d y) : Equivalent x y := by
  constructor <;> intro d
  · rw [equal d]; exact CommonNominalFullDemand.producerLe_refl _
  · rw [equal d]; exact CommonNominalFullDemand.producerLe_refl _

theorem scoped_carrier_supplies_a_genuine_typed_model_of_every_closed_table538
    {g : SortedGraph537 n} (closed : ExactSortedClosure537 g) :
    TypedGuardedFits538 g (canonicalTypedModel538 g) := by
  intro i
  have fit := closed i
  cases node : g i with
  | unresolved kind =>
    rw [node] at fit
    exact fit
  | ground c =>
    cases c
    · rename_i b
      change Equivalent (sortedCarrier538 g i) (.base b)
      rw [role_ground_value_is_compiled_to_its_existing_carrier_base538 node]
      exact ⟨subtype_refl _,subtype_refl _⟩
    · rfl
  | nominal key children =>
    change Equivalent (sortedCarrier538 g i)
      (nominal key (children.map (typedModelEdge538 (canonicalTypedModel538 g))))
    rw [show typedModelEdge538 (canonicalTypedModel538 g) = sortedCarrierEdge538 g from
      funext (canonical_typed_model_reads_each_edge_with_its_declared_kind538 g)]
    exact carrier_equality_follows_from_identical_observations538
      (sorted_carrier_compares_as_its_declared_kind_nominal_application538 node)

theorem an_actual_typed_fitted_row_is_empty_in_the_supported_fragment538
    {g : SortedGraph537 n} {m : TypedVertexModel538 n} (closed : ExactSortedClosure537 g)
    (fit : TypedGuardedFits538 g m) {i : Fin n} (kind : (g i).kind = .row) :
    m.effects i = Common.rowEmpty := by
  have row := fit i
  rw [a_verified_row_vertex_is_an_empty_effect_ground538 closed kind] at row
  exact row

end Yulang.G21OriginalKind535
