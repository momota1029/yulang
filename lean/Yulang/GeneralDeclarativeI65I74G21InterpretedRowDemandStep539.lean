import Yulang.GeneralDeclarativeI65I74G21ParametricRowObservation539

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind)
open CommonNominalFullCarrier (ArgumentEquivalent Equivalent Subtype nominal observeTy)

def InterpretedVertexSame539 (table : RowAwareTable539 n) (rows : RowAssignment539) (i j : Fin n) : Prop :=
  (table i).label.kind = (table j).label.kind ∧
  ((table i).label.kind = .value → Equivalent (interpretedValue539 table rows i) (interpretedValue539 table rows j)) ∧
  ((table i).label.kind = .row → interpretedRow539 table rows i = interpretedRow539 table rows j)

theorem named_row_vertex_is_the_only_certified_row_kind539
    {table : RowAwareTable539 n} {i : Fin n} (kind : (table i).label.kind = .row) :
    ∃ name, (table i).label = .namedRow name := by
  cases h : (table i).label <;> simp_all [RowAwareLabel539.kind]

theorem an_interpreted_value_vertex_is_a_base_or_nominal539
    {table : RowAwareTable539 n} {i : Fin n} (kind : (table i).label.kind = .value) :
    (∃ b, (table i).label = .base b) ∨ (∃ key es, (table i).label = .nominal key es) := by
  cases h : (table i).label <;> simp_all [RowAwareLabel539.kind]

theorem nominal_interpreted_value_cannot_subtype_an_ordinary_base539
    {table : RowAwareTable539 n} {rows : RowAssignment539} {i : Fin n} {key es}
    (nom : (table i).label = .nominal key es) (b : Inference.Base) :
    ¬ Subtype (interpretedValue539 table rows i) (.base b) := by
  intro comp
  have atDepth := comp 0
  rw [interpreted_nominal_preserves_the_real_row_payload_at_every_depth539 nom] at atDepth
  have probe := (CommonNominalFullDemand.producerLe_iff_probe _ _).mp atDepth 0
    ⟨fun _ => .bottom,fun _ => []⟩ (.base b) rfl
  cases probe

theorem full_interpreted_argument_equality_respects_target_kind_and_actual_row_payload539
    {table : RowAwareTable539 n} {rows : RowAssignment539} {a b : Kind × Fin n}
    (ka : (table a.2).label.kind = a.1) (kb : (table b.2).label.kind = b.1)
    (yes : ArgumentEquivalent (interpretedArgument539 table rows a) (interpretedArgument539 table rows b)) :
    a.1 = b.1 ∧ InterpretedVertexSame539 table rows a.2 b.2 := by
  rcases a with ⟨k,i⟩
  rcases b with ⟨l,j⟩
  cases k <;> cases l
  all_goals try exact False.elim yes
  · refine ⟨rfl,ka.trans kb.symm,fun _ => yes,?_⟩
    intro other; rw [ka] at other; cases other
  · refine ⟨rfl,ka.trans kb.symm,?_,fun _ => yes⟩
    intro other; rw [ka] at other; cases other

theorem ordinalwise_interpreted_argument_comparison_gives_ordered_vertex_pairs539
    {table : RowAwareTable539 n} {rows : RowAssignment539}
    {as bs : List (Kind × Fin n)}
    (lengths : as.length = bs.length)
    (ka : ∀ a ∈ as, (table a.2).label.kind = a.1)
    (kb : ∀ b ∈ bs, (table b.2).label.kind = b.1)
    (args : CommonNominalFullCarrier.ArgumentsEquivalent
      (as.map (interpretedArgument539 table rows)) (bs.map (interpretedArgument539 table rows))) :
    SortedEdgeStep538 (InterpretedVertexSame539 table rows) as bs := by
  induction as generalizing bs with
  | nil =>
    cases bs
    · trivial
    · simp at lengths
  | cons a as ih =>
    cases bs with
    | nil => simp at lengths
    | cons b bs =>
      have x := args 0 (interpretedArgument539 table rows a) (interpretedArgument539 table rows b) rfl rfl
      obtain ⟨tag,same⟩ := full_interpreted_argument_equality_respects_target_kind_and_actual_row_payload539
        (ka a (by simp)) (kb b (by simp)) x
      refine ⟨tag,same,ih (Nat.succ.inj lengths) (fun e h => ka e (by simp [h]))
        (fun e h => kb e (by simp [h])) ?_⟩
      intro n v w ha hb
      exact args (n+1) v w ha hb

theorem interpreted_nominal_demand_compares_each_ordered_child_in_its_own_channel539
    {table : RowAwareTable539 n} {rows : RowAssignment539} {i j : Fin n} {key other as bs}
    (kind : RowAwareKinds539 table)
    (left : (table i).label = .nominal key as) (right : (table j).label = .nominal other bs)
    (compares : Subtype (interpretedValue539 table rows i) (interpretedValue539 table rows j)) :
    key = other ∧ SortedEdgeStep538 (InterpretedVertexSame539 table rows) as bs := by
  have mapped : Subtype (nominal key (as.map (interpretedArgument539 table rows)))
      (nominal other (bs.map (interpretedArgument539 table rows))) := by
    intro d; have evidence := compares d
    rwa [actual_nominal_layer_compares_like_the_full_typed_reference_list539 left,
         actual_nominal_layer_compares_like_the_full_typed_reference_list539 right] at evidence
  obtain ⟨same,lengths,args⟩ := (CommonNominalFullCarrier.nominal_regular_invariant_exact ..).mp mapped
  exact ⟨same,ordinalwise_interpreted_argument_comparison_gives_ordered_vertex_pairs539
    (by simpa using lengths) (kind i key as left) (kind j other bs right) args⟩

theorem model_interpreted_vertex_equivalence_is_closed_under_the_exact_typed_step539
    {table : RowAwareTable539 n} {rows : RowAssignment539}
    (kinded : RowAwareKinds539 table) (i j : Fin n) (r : InterpretedVertexSame539 table rows i j) :
    RowAwareNext539 table rows (InterpretedVertexSame539 table rows) i j := by
  cases k : (table i).label.kind with
  | row =>
    have k' := r.1.symm.trans k
    obtain ⟨a,ha⟩ := named_row_vertex_is_the_only_certified_row_kind539 k
    obtain ⟨b,hb⟩ := named_row_vertex_is_the_only_certified_row_kind539 k'
    have agree := r.2.2 k
    simpa [RowAwareNext539,ha,hb,interpretedRow539,RowAwareLabel539.rowOf] using agree
  | value =>
    have k' := r.1.symm.trans k
    have eq := r.2.1 k
    rcases an_interpreted_value_vertex_is_a_base_or_nominal539 k with ⟨a,ha⟩|⟨key,as,ha⟩ <;>
      rcases an_interpreted_value_vertex_is_a_base_or_nominal539 k' with ⟨b,hb⟩|⟨other,bs,hb⟩
    · have h := eq.1
      rw [(interpreted_base_and_row_placeholders_have_distinct_value_layers539 table rows i).1 _ ha,
        (interpreted_base_and_row_placeholders_have_distinct_value_layers539 table rows j).1 _ hb] at h
      simpa [RowAwareNext539,ha,hb] using distinct_value_bases_never_compare_in_the_full_carrier538 h
    · have h := eq.2
      rw [(interpreted_base_and_row_placeholders_have_distinct_value_layers539 table rows i).1 _ ha] at h
      exact False.elim (nominal_interpreted_value_cannot_subtype_an_ordinary_base539 hb _ h)
    · have h := eq.1
      rw [(interpreted_base_and_row_placeholders_have_distinct_value_layers539 table rows j).1 _ hb] at h
      exact False.elim (nominal_interpreted_value_cannot_subtype_an_ordinary_base539 ha _ h)
    · simpa [RowAwareNext539,ha,hb] using
        interpreted_nominal_demand_compares_each_ordered_child_in_its_own_channel539 kinded ha hb eq.1

end Yulang.G21OriginalKind535
