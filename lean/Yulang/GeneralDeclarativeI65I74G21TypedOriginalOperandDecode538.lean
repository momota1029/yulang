import Yulang.GeneralDeclarativeI65I74G21TypedModelEqualityReplay538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind)
open CommonNominalFullCarrier (Argument ArgumentEquivalent Equivalent)
open GeneralNominalCenteredHeadMatExpressions (Expr)

def findTypedExport538 (table : GraphTable537 n) (key : TypedLogicalPlace537) : Option (Fin n) :=
  (List.finRange n).find? (fun j => decide ((table j).exportKey = some key))

def UniqueTypedExports538 (table : GraphTable537 n) : Prop :=
  ∀ i j key, (table i).exportKey = some key → (table j).exportKey = some key → i = j

theorem original_typed_export_lookup_is_exact_with_the_verified_unique_name538
    {table : GraphTable537 n} (unique : UniqueTypedExports538 table) {key} {j : Fin n}
    (here : (table j).exportKey = some key) : findTypedExport538 table key = some j := by
  unfold findTypedExport538
  have existsOne : ((List.finRange n).find? (fun p => decide ((table p).exportKey = some key))).isSome = true :=
    List.find?_isSome.mpr ⟨j,List.mem_finRange j,decide_eq_true here⟩
  cases search : (List.finRange n).find? (fun p => decide ((table p).exportKey = some key)) with
  | none => simp [search] at existsOne
  | some found =>
    have checked := List.find?_some search
    have which : (table found).exportKey = some key := of_decide_eq_true checked
    rw [unique found j key which here]

theorem found_typed_export_lives_at_the_selected_typed_key538
    {table : GraphTable537 n} {key} {j : Fin n}
    (check : findTypedExport538 table key = some j) :
    (table j).exportKey = some key := by
  unfold findTypedExport538 at check
  have pred := List.find?_some check
  exact of_decide_eq_true pred

def decodeTypedOriginalOperand538 (table : GraphTable537 n) (m : TypedVertexModel538 n)
    (kind : Kind) : Expr → Option Argument
  | .variable x => (findTypedExport538 table (typedNameFor537 kind x)).map
        (fun j => typedModelEdge538 m (kind,j))
  | .primitive (.scalar b) [] => if kind = .value then some (.inl (.base b)) else none
  | _ => none

theorem exact_typed_child_has_an_actual_decoding_in_every_typed_model538
    {table : GraphTable537 n} {m : TypedVertexModel538 n} (unique : UniqueTypedExports538 table)
    (fit : TypedGuardedFits538 (fun i => (table i).label) m)
    {kind : Kind} {child : Expr} {target : Fin n}
    (exact : ExactRawAlternativeChild537 table kind child target) :
    ∃ arg, decodeTypedOriginalOperand538 table m kind child = some arg ∧
      ArgumentEquivalent (typedModelEdge538 m (kind,target)) arg := by
  rcases exact with ⟨x,rfl,here,_⟩|⟨b,rfl,rfl,ground⟩
  · refine ⟨typedModelEdge538 m (kind,target),?_,?_⟩
    · simp [decodeTypedOriginalOperand538,original_typed_export_lookup_is_exact_with_the_verified_unique_name538 unique here]
    · cases kind
      · exact ⟨CommonNominalFullCarrier.subtype_refl _,CommonNominalFullCarrier.subtype_refl _⟩
      · rfl
  · refine ⟨.inl (.base b),rfl,?_⟩
    have exactGround := fit target
    change (match (table target).label with
      | .unresolved _ => False
      | .ground (.valueBase name) => Equivalent (m.values target) (.base name)
      | .ground .emptyEffect => m.effects target = Common.rowEmpty
      | .nominal key children => Equivalent (m.values target)
        (CommonNominalFullCarrier.nominal key (children.map (typedModelEdge538 m)))) at exactGround
    rw [ground] at exactGround
    exact exactGround

theorem finite_typed_target_agreement_is_equivalent_in_the_same_typed_solution538
    {table : GraphTable537 n} {m : TypedVertexModel538 n}
    (closed : ExactSortedClosure537 fun i => (table i).label)
    (fit : TypedGuardedFits538 (fun i => (table i).label) m)
    {kind : Kind} {a b : Fin n} (left : (table a).label.kind = kind)
    (obs : CommonRoleGraphBisimulation.ObservationallyEqual table.graph a b) :
    ArgumentEquivalent (typedModelEdge538 m (kind,a)) (typedModelEdge538 m (kind,b)) := by
  have eq := (closed_typed_graph_equality_exactly_matches_scoped_invariant_carrier_equality538 closed a b).mp obs
  have good := (comparison_in_each_genuine_typed_solution_is_exactly_canonical538 closed fit a b).mpr eq
  cases kind
  · exact good.2.1 left
  · exact good.2.2 left

end Yulang.G21OriginalKind535
