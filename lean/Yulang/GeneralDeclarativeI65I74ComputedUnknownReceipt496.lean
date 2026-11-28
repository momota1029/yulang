import Yulang.GeneralDeclarativeI65I74ProjectedAliasClosure496

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeHead320 (State Equation)
open GeneralDeclarativeBounds319 (Bound)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeLowerKnown321
  (Alias Knows constructorTag alias_refl alias_symm alias_mono knows_mono)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support visible visible_iff)

def computedBoundTable496 (s : State) : BoundPairs496 :=
  FiniteClosure496.tabulate (boundNames496 s) (directedBoundGraph496 s)

theorem computed_bound_table_reads_exactly_closure496 (s : State) (a b : Nat) :
    (a,b) ∈ computedBoundTable496 s ↔ directedBoundGraph496 s a b = true := by
  have allow : FiniteClosure496.Contained (directedBoundGraph496 s) (boundNames496 s) := by
    rw [directedBoundGraph496,FiniteClosure496.run_eq (bound_graph_is_contained496 s)]
    exact FiniteClosure496.close_contained (bound_graph_is_contained496 s) _
  rw [← List.contains_iff_mem]
  change FiniteClosure496.lookup (computedBoundTable496 s) a b = _ ↔ _
  unfold computedBoundTable496
  rw [FiniteClosure496.lookup_tabulate_eq _ _ allow]

theorem computed_bound_table_is_closed496 (s : State) : BoundClosure496 s (computedBoundTable496 s) := by
  constructor
  · rintro ⟨a,b⟩ hit
    apply (computed_bound_table_reads_exactly_closure496 s a b).mpr
    exact (FiniteClosure496.run_exact (bound_graph_is_contained496 s) a b).mpr
      (.step (List.contains_iff_mem.mpr hit))
  · intro a b c first last
    apply (computed_bound_table_reads_exactly_closure496 s a c).mpr
    have follows (x y : Nat) (present : (x,y) ∈ computedBoundTable496 s) :
        FiniteClosure496.Walk (initialBounds496 s) x y :=
      (FiniteClosure496.run_exact (bound_graph_is_contained496 s) x y).mp
        ((computed_bound_table_reads_exactly_closure496 s x y).mp present)
    exact (FiniteClosure496.run_exact (bound_graph_is_contained496 s) a c).mpr
      (.along (follows a b first) (follows b c last))

def computeProjectedUnknown496 (s : State) (t : Table) (site : Nat) : FiniteProjectedUnknown496 :=
  let aliasGraph := projectedAliasGraph496 s t
  ⟨computedBoundTable496 s,(projectedRegionPool496 s t site).filter (aliasGraph site)⟩

theorem computed_region_member_exact496 {s : State} {t : Table} (attached : Attached s t)
    (site n : Nat) :
    n ∈ (computeProjectedUnknown496 s t site).region ↔
      n ∈ projectedRegionPool496 s t site ∧ Alias (restriction (support attached)) site n := by
  simp only [computeProjectedUnknown496,List.mem_filter,projected_alias_graph_exact496 attached]

theorem computed_projected_unknown_receipt_is_exact496 {s : State} {t : Table}
    (attached : Attached s t) (site : Nat) :
    checkFiniteProjectedUnknown496 s t site (computeProjectedUnknown496 s t site) = true ↔
      ∀ tag, ¬ Knows (restriction (support attached)) site tag := by
  refine ⟨finite_projected_unknown_receipt_is_sound496 attached,?_⟩
  intro none
  apply (check_finite_projected_unknown_exact496 s t site _).mpr
  let r := (computeProjectedUnknown496 s t site).region
  have agree (a b : Nat) (x : a ∈ projectedRegionPool496 s t site)
      (y : b ∈ projectedRegionPool496 s t site)
      (same : Alias (restriction (support attached)) a b) : a ∈ r ↔ b ∈ r := by
    change a ∈ (computeProjectedUnknown496 s t site).region ↔ b ∈ (computeProjectedUnknown496 s t site).region
    rw [computed_region_member_exact496 attached,computed_region_member_exact496 attached]
    exact ⟨fun h => ⟨y,.trans h.2 same⟩,fun h => ⟨x,.trans h.2 (alias_symm same)⟩⟩
  refine ⟨computed_bound_table_is_closed496 s,
    (computed_region_member_exact496 attached _ _).mpr ⟨List.mem_cons_self,alias_refl _⟩,?_,?_,?_⟩
  · intro a b first last
    have co (x y : Nat) (edge : (x,y) ∈ computedBoundTable496 s) :
        x ∈ boundNames496 s ∧ y ∈ boundNames496 s ∧ Bound s.normal x y := by
      rw [computedBoundTable496,FiniteClosure496.tabulate,List.mem_filter,FiniteClosure496.mem_product] at edge
      exact ⟨edge.1.1,edge.1.2,(check_directed_bound_exact496 s _ _).mp (.inr edge.2)⟩
    obtain ⟨aIn,bIn,lo⟩ := co a b first
    have hi := (co b a last).2.2
    exact agree a b (List.mem_cons_of_mem _ (List.mem_append_left _ aIn))
      (List.mem_cons_of_mem _ (List.mem_append_left _ bIn)) (.bounds lo hi)
  · intro a b row
    have both : a ∈ [a,b] ∧ b ∈ [a,b] := by simp
    exact agree a b (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨⟨a,.variable b⟩,row,both.1⟩))) (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨a,.variable b⟩,row,both.2⟩)))
      (.forward ((visible_iff attached _).mpr row))
  · intro row present tag tagged inside
    exact none tag ⟨row,(visible_iff attached _).mpr present,
      ((computed_region_member_exact496 attached _ _).mp inside).2,tagged⟩

theorem projected_constructor_survives_more_visible_support496 {s : State} {a b : Table}
    (left : Attached s a) (right : Attached s b) (subset : visible a ⊆ visible b) (site : Nat)
    (known : checkProjectedConstructor496 s a site = true) :
    checkProjectedConstructor496 s b site = true := by
  obtain ⟨tag,source⟩ := (check_projected_constructor_exact496 left site).mp known
  apply (check_projected_constructor_exact496 right site).mpr
  refine ⟨tag,knows_mono (s := restriction (support left)) (t := restriction (support right)) rfl ?_ source⟩
  intro row seen
  exact (visible_iff right _).mpr (subset ((visible_iff left _).mp seen))

theorem projected_constructor_ignores_visibility_encoding496 {s : State} {a b : Table}
    (left : Attached s a) (right : Attached s b)
    (same : ∀ row, row ∈ visible a ↔ row ∈ visible b) (site : Nat) :
    checkProjectedConstructor496 s a site = checkProjectedConstructor496 s b site := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨projected_constructor_survives_more_visible_support496 left right
      (fun row present => (same row).mp present) site,
    projected_constructor_survives_more_visible_support496 right left
      (fun row present => (same row).mpr present) site⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
