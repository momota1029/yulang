import Yulang.GeneralDeclarativeI65I74G21CompleteRawAlternatives537

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open CommonRoleGraphBisimulation (Relation Bisimulation checkBisimulation check_bisimulation_exact
  ObservationallyEqual bisimulation_observations)

def typedNameFor537 (k : Kind) (x : Nat) : TypedLogicalPlace537 :=
  match k with
  | .value => .value x
  | .row => .effectRow x

def checkRawAlternativeChild537 (table : GraphTable537 n) (k : Kind) (child : Expr) (target : Fin n) : Bool :=
  match child with
  | .variable x =>
      decide ((table target).exportKey = some (typedNameFor537 k x) ∧ (table target).label.kind = k)
  | .primitive (.scalar b) [] =>
      decide (k = .value ∧ (table target).label = .ground (.valueBase b))
  | _ => false

def ExactRawAlternativeChild537 (table : GraphTable537 n) (k : Kind) (child : Expr) (target : Fin n) : Prop :=
  (∃ x, child = .variable x ∧ (table target).exportKey = some (typedNameFor537 k x) ∧
       (table target).label.kind = k) ∨
    ∃ b, child = .primitive (.scalar b) [] ∧ k = .value ∧ (table target).label = .ground (.valueBase b)

theorem alternate_operand_lookup_is_exact_without_crossing_namespaces537
    {table : GraphTable537 n} {kind child target} :
    checkRawAlternativeChild537 table kind child target = true ↔
      ExactRawAlternativeChild537 table kind child target := by
  constructor
  · intro h
    unfold checkRawAlternativeChild537 at h
    split at h
    · exact .inl ⟨_,rfl,of_decide_eq_true h⟩
    · exact .inr ⟨_,rfl,of_decide_eq_true h⟩
    · cases h
  · rintro (⟨x,rfl,found,sort⟩|⟨base,rfl,h,tag⟩)
    · simp [checkRawAlternativeChild537,found,sort]
    · simp [checkRawAlternativeChild537,h,tag]

def checkAlignedAlternatives537 (table : GraphTable537 n) (rel : Relation n) :
    List (Kind × Fin n) → List Expr → List (Fin n) → Bool
  | [],[],[] => true
  | (k,a)::as,raw::rs,b::bs =>
      checkRawAlternativeChild537 table k raw b && decide ((a,b) ∈ rel) &&
        checkAlignedAlternatives537 table rel as rs bs
  | _,_,_ => false

inductive OrderedFiniteAlignment537 (table : GraphTable537 n) :
    List (Kind × Fin n) → List Expr → List (Fin n) → Prop
  | nil : OrderedFiniteAlignment537 table [] [] []
  | cons : ExactRawAlternativeChild537 table k child b →
      ObservationallyEqual table.graph a b →
      OrderedFiniteAlignment537 table as rs bs →
      OrderedFiniteAlignment537 table ((k,a)::as) (child::rs) (b::bs)

theorem accepted_finite_alternative_alignment_keeps_every_ordered_child537
    {table : GraphTable537 n} {rel : Relation n}
    (rels : Bisimulation table.graph rel) {left raw right}
    (ran : checkAlignedAlternatives537 table rel left raw right = true) :
    OrderedFiniteAlignment537 table left raw right := by
  induction left generalizing raw right with
  | nil =>
    cases raw <;> cases right
    · exact .nil
    all_goals cases ran
  | cons first rest ih =>
    rcases first with ⟨k,a⟩
    cases raw with
    | nil => cases ran
    | cons head tail =>
      cases right with
      | nil => cases ran
      | cons b bs =>
        obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ran
        obtain ⟨seen,pair⟩ := Bool.and_eq_true_iff.mp h
        exact .cons (alternate_operand_lookup_is_exact_without_crossing_namespaces537.mp seen)
          (fun depth => bisimulation_observations table.graph rel rels depth a b (of_decide_eq_true pair))
          (ih t)

end Yulang.G21OriginalKind535
