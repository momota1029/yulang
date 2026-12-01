import Yulang.GeneralDeclarativeI65I74G21InterpretedRowCarrier539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind)
open CommonRoleGraphBisimulation (View observe ObservationallyEqual)

def ExactModelRowColors539 (table : RowAwareTable539 n) (rows : RowAssignment539) (colors : Nat → Nat) : Prop :=
  ∀ i j a b, (table i).label = .namedRow a → (table j).label = .namedRow b →
    (colors a = colors b ↔ rows a = rows b)

def RowAwareNext539 (table : RowAwareTable539 n) (rows : RowAssignment539)
    (R : Fin n → Fin n → Prop) (i j : Fin n) : Prop :=
  match (table i).label,(table j).label with
  | .base b,.base c => b = c
  | .namedRow a,.namedRow b => rows a = rows b
  | .nominal key as,.nominal other bs => key = other ∧ SortedEdgeStep538 R as bs
  | _,_ => False

theorem row_aware_graph_keeps_value_and_effect_kinds_at_every_observation538_539
    {table : RowAwareTable539 n} {colors : Nat → Nat} {i j : Fin n}
    (eq : ObservationallyEqual (rowAwareGraph539 table colors) i j) :
    (table i).label.kind = (table j).label.kind := by
  have h := eq 1
  cases a : (table i).label <;> cases b : (table j).label
  all_goals try rfl
  all_goals
    simp only [observe,rowAwareGraph539,a,b] at h
    try exact (by cases h)
  · have clash := View.scalar.inj h
    rename_i t x
    cases t <;> simp [groundColorCode537] at clash <;> omega
  · have clash := View.scalar.inj h
    rename_i x t
    cases t <;> simp [groundColorCode537] at clash <;> omega

theorem paired_row_aware_observation_lists_recover_order_and_type539
    {table : RowAwareTable539 n} {colors : Nat → Nat}
    {as bs : List (Kind × Fin n)}
    (aKinds : ∀ e ∈ as, (table e.2).label.kind = e.1)
    (bKinds : ∀ e ∈ bs, (table e.2).label.kind = e.1)
    (same : ∀ d, as.map (fun e => observe (rowAwareGraph539 table colors) d e.2) =
      bs.map (fun e => observe (rowAwareGraph539 table colors) d e.2)) :
    SortedEdgeStep538 (ObservationallyEqual (rowAwareGraph539 table colors)) as bs := by
  induction as generalizing bs with
  | nil =>
    cases bs
    · trivial
    · have h := same 0; simp at h
  | cons a as ih =>
    cases bs with
    | nil => have h := same 0; simp at h
    | cons b bs =>
      have find : ObservationallyEqual (rowAwareGraph539 table colors) a.2 b.2 :=
        fun d => (List.cons.inj (same d)).1
      have kind := row_aware_graph_keeps_value_and_effect_kinds_at_every_observation538_539 find
      rw [aKinds a (by simp),bKinds b (by simp)] at kind
      exact ⟨kind,find,ih (fun e h => aKinds e (by simp [h]))
        (fun e h => bKinds e (by simp [h])) (fun d => (List.cons.inj (same d)).2)⟩

theorem exact_row_color_observations_force_the_same_real_payload_and_ordered_neighbors539
    {table : RowAwareTable539 n} {rows : RowAssignment539} {colors : Nat → Nat}
    (kinded : RowAwareKinds539 table) (ok : ExactModelRowColors539 table rows colors) {i j : Fin n}
    (eq : ObservationallyEqual (rowAwareGraph539 table colors) i j) :
    RowAwareNext539 table rows (ObservationallyEqual (rowAwareGraph539 table colors)) i j := by
  have head := eq 1
  have sorts := row_aware_graph_keeps_value_and_effect_kinds_at_every_observation538_539 eq
  cases hi : (table i).label <;> cases hj : (table j).label <;>
    simp only [RowAwareNext539,hi,hj,RowAwareLabel539.kind] at sorts ⊢
  all_goals try cases sorts
  all_goals simp only [observe,rowAwareGraph539,hi,hj] at head
  case base.base a b =>
    exact GroundColor537.valueBase.inj (ground_color_codes_are_injective537 (View.scalar.inj head))
  case base.nominal a key other => cases head
  case nominal.base key xs b => cases head
  case namedRow.namedRow a b =>
    apply (ok i j a b hi hj).mp
    have code := View.scalar.inj head
    omega
  case nominal.nominal key as other bs =>
    refine ⟨(View.nominal.inj head).1,paired_row_aware_observation_lists_recover_order_and_type539
      (kinded i key as hi) (kinded j other bs hj) ?_⟩
    intro d
    have full := eq (d+1)
    simp only [observe,rowAwareGraph539,hi,hj,List.map_map,Function.comp_def] at full
    exact (View.nominal.inj full).2

theorem a_stable_typed_row_relation_preserves_every_finite_graph_observation539
    {table : RowAwareTable539 n} {rows : RowAssignment539} {colors : Nat → Nat}
    (ok : ExactModelRowColors539 table rows colors) {R : Fin n → Fin n → Prop}
    (step : ∀ i j, R i j → RowAwareNext539 table rows R i j) :
    ∀ i j, R i j → ObservationallyEqual (rowAwareGraph539 table colors) i j := by
  intro i j pair d
  induction d generalizing i j with
  | zero => rfl
  | succ d ih =>
    have one := step i j pair
    cases hi : (table i).label <;> cases hj : (table j).label <;> simp only [RowAwareNext539,hi,hj] at one
    all_goals try exact False.elim one
    case base.base a b => simp [observe,rowAwareGraph539,hi,hj,one]
    case namedRow.namedRow a b =>
      have same := (ok i j a b hi hj).mpr one
      simp [observe,rowAwareGraph539,hi,hj,same]
    case nominal.nominal k as l bs =>
      obtain ⟨same,children⟩ := one
      have map := paired_sorted_edges_have_entire_ordered_mapped_lists538
        (f:=fun e => observe (rowAwareGraph539 table colors) d e.2)
        (fun a b _ h => ih a.2 b.2 h) children
      simp [observe,rowAwareGraph539,hi,hj,same,List.map_map,Function.comp_def,map]

end Yulang.G21OriginalKind535
