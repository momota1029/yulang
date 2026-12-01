import Yulang.GeneralDeclarativeI65I74G07IncrementalAliasTableData513

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

def collectAliasClassesFromEdges513 (names : List Nat) (edges : List (Nat × Nat)) :
    RawAliasRepresentativeTable513 :=
  edges.foldr (fun x t => mergeStoredAliasLabels513 t x.1 x.2) (identityRawAliasTable513 names)

theorem collecting_actual_alias_generators_keeps_labels_in_the_original_pool513
    (names : List Nat) (edges : List (Nat × Nat))
    (actual : ∀ e ∈ edges, e.1 ∈ names ∧ e.2 ∈ names) :
    LabelsStayInTheirRawSupport513 names (collectAliasClassesFromEdges513 names edges) := by
  induction edges with
  | nil => exact identity_raw_alias_table_has_exactly_its_actual_names513 names
  | cons edge tail ih =>
    have prior := ih (fun e seen => actual e (List.mem_cons_of_mem _ seen))
    have member := actual edge List.mem_cons_self
    exact merging_stored_alias_classes_keeps_the_address_pool_and_its_value_pool513 prior
      edge.1 edge.2 member.1 member.2

theorem class_labels_read_exactly_the_equivalence_generated_by_all_processed_literal_edges513
    (names : List Nat) (edges : List (Nat × Nat))
    (actual : ∀ e ∈ edges, e.1 ∈ names ∧ e.2 ∈ names) (a b : Nat) :
    (collectAliasClassesFromEdges513 names edges).lookup a =
      (collectAliasClassesFromEdges513 names edges).lookup b ↔ GeneratedAliasConnections513 edges a b := by
  induction edges generalizing a b with
  | nil =>
    change (identityRawAliasTable513 names).lookup a = (identityRawAliasTable513 names).lookup b ↔ _
    simp only [identity_raw_alias_table_lookup_is_the_original_name513,
      no_written_alias_edges_generate_only_identity513]
  | cons edge rest ih =>
    let t := collectAliasClassesFromEdges513 names rest
    have inside : ∀ e ∈ rest, e.1 ∈ names ∧ e.2 ∈ names :=
      fun e seen => actual e (List.mem_cons_of_mem _ seen)
    have members := actual edge List.mem_cons_self
    have prior := collecting_actual_alias_generators_keeps_labels_in_the_original_pool513 names rest inside
    change (mergeStoredAliasLabels513 t edge.1 edge.2).lookup a =
      (mergeStoredAliasLabels513 t edge.1 edge.2).lookup b ↔ _
    rw [stored_merge_is_the_same_exact_mathematical_label_collapse513 prior _ _ members.1,
      stored_merge_is_the_same_exact_mathematical_label_collapse513 prior _ _ members.1]
    rcases edge with ⟨x,y⟩
    exact one_literal_edge_extends_exactly_the_two_equivalence_classes513 rest t.lookup (ih inside) x y a b

theorem the_incremental_alias_result_has_one_row_per_retained_name513
    (names : List Nat) (edges : List (Nat × Nat)) :
    (collectAliasClassesFromEdges513 names edges).addresses.length = names.length := by
  induction edges with
  | nil => simp [collectAliasClassesFromEdges513,identityRawAliasTable513]
  | cons edge tail ih =>
    change (mergeStoredAliasLabels513 (collectAliasClassesFromEdges513 names tail) edge.1 edge.2).addresses.length = _
    simpa [mergeStoredAliasLabels513] using ih

def scanAliasGeneratorGrid513 (writers endpoints : List Nat) (edge : Nat → Nat → Bool)
    (initial : RawAliasRepresentativeTable513) : RawAliasRepresentativeTable513 :=
  writers.foldr (fun a beforeRow =>
    endpoints.foldr (fun b t => if edge a b then mergeStoredAliasLabels513 t a b else t) beforeRow) initial

theorem scanning_on_demand_has_exactly_the_same_result_as_folding_the_finite_edge_table513
    (writers endpoints : List Nat) (edge : Nat → Nat → Bool) (initial : RawAliasRepresentativeTable513) :
    scanAliasGeneratorGrid513 writers endpoints edge initial =
      ((writers.flatMap fun a => endpoints.map fun b => (a,b)).filter (fun e => edge e.1 e.2)).foldr
        (fun e t => mergeStoredAliasLabels513 t e.1 e.2) initial := by
  have row (a : Nat) (bs : List Nat) (t : RawAliasRepresentativeTable513) :
      bs.foldr (fun b t => if edge a b then mergeStoredAliasLabels513 t a b else t) t =
        ((bs.map fun b => (a,b)).filter (fun e => edge e.1 e.2)).foldr
          (fun e t => mergeStoredAliasLabels513 t e.1 e.2) t := by
    induction bs with
    | nil => rfl
    | cons b rest ih =>
      cases bit : edge a b <;> simp [bit,ih]
  induction writers with
  | nil => rfl
  | cons a rest ih =>
    unfold scanAliasGeneratorGrid513 at *
    simp only [List.foldr_cons,List.flatMap_cons,List.filter_append,List.foldr_append,← ih,row]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
