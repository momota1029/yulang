import Yulang.GeneralDeclarativeI65I74G21FullUnionConcreteGraphCounterfit542

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open CommonRoleGraphBisimulation (ObservationallyEqual)
open CommonDeclaredNominalInspection (Kind)

def codeRows (color : Nat → Nat) : RowAssignment539 :=
  fun a o => o = (color a,[])

theorem code_rows_equal_exactly_at_equal_codes (color : Nat → Nat) (a b : Nat) :
    codeRows color a = codeRows color b ↔ color a = color b := by
  constructor
  · intro eq
    have yes : codeRows color a (color a,[]) := rfl
    rw [eq] at yes
    exact congrArg Prod.fst yes
  · intro eq
    unfold codeRows; rw [eq]

theorem pseudo_code_rows_have_exact_graph_colors (table : RowAwareTable539 n) (color : Nat → Nat) :
    ExactModelRowColors539 table (codeRows color) color :=
  fun _ _ a b _ _ => (code_rows_equal_exactly_at_equal_codes color a b).symm

def UniversalColorContract {M : Type} (table : RowAwareTable539 n)
    (rows : M → RowAssignment539) (color : Nat → Nat) : Prop :=
  ∀ i j a b, (table i).label = .namedRow a → (table j).label = .namedRow b →
    (color a = color b ↔ ∀ m, rows m a = rows m b)

theorem exact_universal_colors_have_real_payload_soundness_in_each_model
    {M : Type} {table : RowAwareTable539 n} {rows : M → RowAssignment539} {color : Nat → Nat}
    (kinded : RowAwareKinds539 table) (cert : UniversalColorContract table rows color)
    (m : M) (i j : Fin n) (ob : ObservationallyEqual (rowAwareGraph539 table color) i j) :
    InterpretedVertexSame539 table (rows m) i j := by
  let r := ObservationallyEqual (rowAwareGraph539 table color)
  have step (a b : Fin n) (eq : r a b) : RowAwareNext539 table (rows m) r a b := by
    have known := exact_row_color_observations_force_the_same_real_payload_and_ordered_neighbors539
      kinded (pseudo_code_rows_have_exact_graph_colors table color) eq
    cases h : (table a).label <;> cases g : (table b).label <;> simp only [RowAwareNext539,h,g] at known ⊢
    all_goals try exact known
    exact (cert a b _ _ h g).mp ((code_rows_equal_exactly_at_equal_codes color _ _).mp known) m
  have full := fun d => a_stable_row_aware_step_preserves_regular_carrier_observations_at_every_depth539 step d i j ob
  exact ⟨row_aware_graph_keeps_value_and_effect_kinds_at_every_observation538_539 ob,
    fun _ => carrier_equality_follows_from_identical_observations538 full,
    fun _ => one_interpreted_row_aware_step_preserves_the_actual_row_payload539 (step i j ob)⟩

theorem simultaneous_sorted_edges_commute_with_a_nonempty_model_family
    {M : Type} (existsModel : Nonempty M) (r : M → Fin n → Fin n → Prop)
    (as bs : List (Kind × Fin n))
    (each : ∀ m, SortedEdgeStep538 (r m) as bs) :
    SortedEdgeStep538 (fun i j => ∀ m, r m i j) as bs := by
  obtain ⟨m₀⟩ := existsModel
  induction as generalizing bs with
  | nil => cases bs <;> exact each m₀
  | cons a as ih =>
    cases bs with
    | nil => exact each m₀
    | cons b bs => exact ⟨(each m₀).1,fun m => (each m).2.1,ih bs (fun m => (each m).2.2)⟩

theorem fixed_effect_universal_graph_equals_all_interpreted_models_without_a_single_separator
    {M : Type} (existsModel : Nonempty M) {table : RowAwareTable539 n}
    {rows : M → RowAssignment539} {color : Nat → Nat}
    (kinded : RowAwareKinds539 table) (cert : UniversalColorContract table rows color) (i j : Fin n) :
    ObservationallyEqual (rowAwareGraph539 table color) i j ↔
      ∀ m, InterpretedVertexSame539 table (rows m) i j := by
  constructor
  · intro eq m
    exact exact_universal_colors_have_real_payload_soundness_in_each_model kinded cert m i j eq
  · intro all
    let r := fun a b => ∀ m, InterpretedVertexSame539 table (rows m) a b
    have step (a b : Fin n) (known : r a b) : RowAwareNext539 table (codeRows color) r a b := by
      have every (m : M) := model_interpreted_vertex_equivalence_is_closed_under_the_exact_typed_step539 kinded a b (known m)
      obtain ⟨m₀⟩ := existsModel
      have one := every m₀
      cases h : (table a).label <;> cases g : (table b).label <;> simp only [RowAwareNext539,h,g] at every one ⊢
      all_goals try exact one
      case namedRow.namedRow x y =>
        exact (code_rows_equal_exactly_at_equal_codes color x y).mpr ((cert a b x y h g).mpr every)
      case nominal.nominal =>
        exact ⟨one.1,simultaneous_sorted_edges_commute_with_a_nonempty_model_family ⟨m₀⟩ _ _ _
          (fun m => (every m).2)⟩
    exact a_stable_typed_row_relation_preserves_every_finite_graph_observation539
      (pseudo_code_rows_have_exact_graph_colors table color) step i j all

end Yulang.G21OriginalKind535.FixedEffect545
