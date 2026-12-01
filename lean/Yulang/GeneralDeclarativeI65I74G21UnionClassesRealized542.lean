import Yulang.GeneralDeclarativeI65I74G21UnionNamedClasses542
import Yulang.GeneralDeclarativeI65I74G21FiniteUnionSeparationRoster542

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (RowTerm)

theorem the_one_real_union_model_realizes_all_listed_bidirectional_equalities542
    (cs qs : List UnionRowConstraint541) {a b : RowTerm Nat}
    (ab : (a,b) ∈ qs) (ba : (b,a) ∈ qs) :
    pureUnionEquality542 cs a b ↔
      a.eval CommonNominalFullCarrier.model (oneActualUnionSeparatingAssignment542 cs qs) =
        b.eval CommonNominalFullCarrier.model (oneActualUnionSeparatingAssignment542 cs qs) := by
  constructor
  · intro universal
    exact universal _ (the_one_common_union_separator_satisfies_all_actual_written_premises542 cs qs)
  · intro same
    apply (checking_mutual_union_inclusion_is_exactly_actual_row_equality542 cs a b).mp
    unfold checkUnionRowEquality542
    rw [Bool.and_eq_true,deduplicated_union_checker_returns_the_same_boolean541,
      deduplicated_union_checker_returns_the_same_boolean541]
    have oneSide (x y : RowTerm Nat) (listed : (x,y) ∈ qs)
        (below : Common.rowLe (x.eval CommonNominalFullCarrier.model (oneActualUnionSeparatingAssignment542 cs qs))
          (y.eval CommonNominalFullCarrier.model (oneActualUnionSeparatingAssignment542 cs qs))) :
        checkFiniteUnionSliceEntailment541 cs x y = true := by
      cases result : checkFiniteUnionSliceEntailment541 cs x y with
      | true => rfl
      | false =>
        exact False.elim
          (one_concrete_union_model_simultaneously_refutes_every_listed_false_query542 cs qs listed result below)
    exact ⟨oneSide a b ab (same ▸ Common.rowLe_refl _),
      oneSide b a ba (same.symm ▸ Common.rowLe_refl _)⟩

def allNamedUnionQueries542 (names : List Nat) : List UnionRowConstraint541 :=
  names.flatMap (fun a => names.map (fun b => (.var a,.var b)))

theorem all_named_union_queries_include_every_pair_of_original_names542
    (names : List Nat) {a b : Nat} (ha : a ∈ names) (hb : b ∈ names) :
    (RowTerm.var a,RowTerm.var b) ∈ allNamedUnionQueries542 names :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

theorem computed_union_classes_match_actual_row_values_in_the_single_named_separator542
    (cs : List UnionRowConstraint541) (names : List Nat) {a b : Nat}
    (ha : a ∈ names) (hb : b ∈ names) :
    unionNamedClass542 cs names a = unionNamedClass542 cs names b ↔
    ((oneActualUnionSeparatingAssignment542 cs (allNamedUnionQueries542 names)) a).2 =
      ((oneActualUnionSeparatingAssignment542 cs (allNamedUnionQueries542 names)) b).2 := by
  exact (finite_union_named_colors_identify_exactly_equal_effects_on_the_roster542 cs names ha).trans
    (the_one_real_union_model_realizes_all_listed_bidirectional_equalities542 cs _
      (all_named_union_queries_include_every_pair_of_original_names542 names ha hb)
      (all_named_union_queries_include_every_pair_of_original_names542 names hb ha))

end Yulang.G21OriginalKind535
