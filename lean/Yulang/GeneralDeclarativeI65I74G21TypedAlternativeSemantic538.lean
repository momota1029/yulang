import Yulang.GeneralDeclarativeI65I74G21TypedOriginalOperandDecode538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind)
open CommonRoleOutermostResolver (All₂)
open CommonNominalFullCarrier (Argument ArgumentEquivalent ArgumentsEquivalent Equivalent nominal
  nominal_regular_invariant_exact)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeLowerKnown321 (Alias)
open GeneralDeclarativeI65.I72.ObservationRawAlias471 (ClassWire)
open GeneralDeclarativeI65.I72.ObservationSyntax471 (isDefinedAt)

theorem typed_argument_equivalence_composes538 {a b c : Argument}
    (one : ArgumentEquivalent a b) (two : ArgumentEquivalent b c) :
    ArgumentEquivalent a c := by
  cases a <;> cases b <;> cases c
  all_goals first
    | exact False.elim one
    | exact False.elim two
    | exact typed_equivalence_is_transitive538 one two
    | exact one.trans two

theorem source_ordered_equivalent_arguments_entail_equivalent_nominal_values538
    (key : Nat) {a b : List Argument} (pairs : All₂ ArgumentEquivalent a b) :
    Equivalent (nominal key a) (nominal key b) := by
  have properties : a.length = b.length ∧ ArgumentsEquivalent a b ∧ ArgumentsEquivalent b a := by
    induction pairs with
    | nil =>
      refine ⟨rfl,?_,?_⟩ <;> intro i x y hx _ <;> simp at hx
    | @cons x y as bs same rest ih =>
      obtain ⟨len,forward,backward⟩ := ih
      have reverse : ArgumentEquivalent y x := by
        cases x <;> cases y
        all_goals first | exact same | exact ⟨same.2,same.1⟩ | exact same.symm
      refine ⟨congrArg Nat.succ len,?_,?_⟩
      · intro i u v hu hv
        cases i with
        | zero =>
          change some x = some u at hu
          change some y = some v at hv
          cases Option.some.inj hu
          cases Option.some.inj hv
          exact same
        | succ i => exact forward i u v hu hv
      · intro i u v hu hv
        cases i with
        | zero =>
          change some y = some u at hu
          change some x = some v at hv
          cases Option.some.inj hu
          cases Option.some.inj hv
          exact reverse
        | succ i => exact backward i u v hu hv
  exact ⟨(nominal_regular_invariant_exact ..).mpr ⟨rfl,properties.1,properties.2.1⟩,
    (nominal_regular_invariant_exact ..).mpr ⟨rfl,properties.1.symm,properties.2.2⟩⟩

def decodeTypedOriginalArgs538 (table : GraphTable537 n) (m : TypedVertexModel538 n) :
    List Kind → List Expr → Option (List Argument)
  | [],[] => some []
  | k::ks,child::children => do
      let first ← decodeTypedOriginalOperand538 table m k child
      let tail ← decodeTypedOriginalArgs538 table m ks children
      pure (first::tail)
  | _,_ => none

theorem aligned_original_alternative_recovers_each_written_argument_in_every_typed_solution538
    {table : GraphTable537 n} {m : TypedVertexModel538 n}
    (closed : ExactSortedClosure537 (fun i => (table i).label))
    (unique : UniqueTypedExports538 table)
    (fit : TypedGuardedFits538 (fun i => (table i).label) m)
    {primary written alternate}
    (all : OrderedFiniteAlignment537 table primary written alternate)
    (kind : ∀ e ∈ primary, (table e.2).label.kind = e.1) :
    ∃ args, decodeTypedOriginalArgs538 table m (primary.map Prod.fst) written = some args ∧
      All₂ ArgumentEquivalent (primary.map (typedModelEdge538 m)) args := by
  induction all with
  | nil => exact ⟨[],rfl,.nil⟩
  | @cons k child b a as rs bs localChild obs tail ih =>
    obtain ⟨value,step,equal⟩ :=
      exact_typed_child_has_an_actual_decoding_in_every_typed_model538 unique fit localChild
    obtain ⟨args,ran,align⟩ := ih (fun p hp => kind p (by simp [hp]))
    have localMeaning := finite_typed_target_agreement_is_equivalent_in_the_same_typed_solution538 closed fit
      (kind (k,a) (by simp)) obs
    refine ⟨value::args,?_,.cons (typed_argument_equivalence_composes538 localMeaning equal) align⟩
    simp [decodeTypedOriginalArgs538,step,ran]

theorem exact_original_alternate_row_equation_holds_in_every_typed_solution538
    {table : GraphTable537 n} (closed : ExactSortedClosure537 (fun i => (table i).label))
    (unique : UniqueTypedExports538 table)
    {parent : Fin n} {key edges} (shape : (table parent).label = .nominal key edges)
    {raw : Raw537} {name : Nat} {cls : ClassWire} {wire : AlternativeWire537 n}
    (accepted : checkOwnedAlternative537 raw name cls table key edges wire = true) :
    ∃ (physical : Equation) (written : List Expr),
      raw.equations[wire.rawOrdinal]? = some physical ∧ Alias raw name physical.left ∧
      isDefinedAt physical.left physical = true ∧ physical.right = .nominal key written ∧
      ∀ m, TypedGuardedFits538 (fun i => (table i).label) m →
        ∃ args, decodeTypedOriginalArgs538 table m (edges.map Prod.fst) written = some args ∧
          Equivalent (m.values parent) (nominal key args) := by
  obtain ⟨physical,written,real,owner,defined,body,align⟩ :=
    original_alternative_receipt_uses_the_same_owner_and_every_real_operand537 accepted
  refine ⟨physical,written,real,owner,defined,body,fun m fits => ?_⟩
  have allKinds := closed parent
  have rule := fits parent
  change completeSortedNode537 (fun i => (table i).label) (table parent).label at allKinds
  change (match (table parent).label with
    | .unresolved _ => False
    | .ground (.valueBase b) => Equivalent (m.values parent) (.base b)
    | .ground .emptyEffect => m.effects parent = Common.rowEmpty
    | .nominal tag xs => Equivalent (m.values parent) (nominal tag (xs.map (typedModelEdge538 m)))) at rule
  rw [shape] at allKinds rule
  obtain ⟨args,found,meaning⟩ :=
    aligned_original_alternative_recovers_each_written_argument_in_every_typed_solution538 closed unique fits align allKinds
  exact ⟨args,found,typed_equivalence_is_transitive538 rule
    (source_ordered_equivalent_arguments_entail_equivalent_nominal_values538 key meaning)⟩

end Yulang.G21OriginalKind535
