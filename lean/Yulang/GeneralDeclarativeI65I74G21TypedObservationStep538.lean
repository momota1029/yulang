import Yulang.GeneralDeclarativeI65I74G21CarrierDemandInversion538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind)
open CommonRoleGraphBisimulation (View observe ObservationallyEqual)

def SortedEdgeStep538 (R : Fin n → Fin n → Prop) :
    List (Kind × Fin n) → List (Kind × Fin n) → Prop
  | [],[] => True
  | a::xs,b::ys => a.1 = b.1 ∧ R a.2 b.2 ∧ SortedEdgeStep538 R xs ys
  | _,_ => False

def SortedNodeStep538 (g : SortedGraph537 n) (R : Fin n → Fin n → Prop) (i j : Fin n) : Prop :=
  match g i,g j with
  | .ground c,.ground d => c = d
  | .nominal key a,.nominal other b => key = other ∧ SortedEdgeStep538 R a b
  | _,_ => False

theorem paired_sorted_edges_have_entire_ordered_mapped_lists538
    {R : Fin n → Fin n → Prop} {A : Type} {f : Kind × Fin n → A}
    (read : ∀ a b, a.1 = b.1 → R a.2 b.2 → f a = f b)
    {first last} (ok : SortedEdgeStep538 R first last) :
    first.map f = last.map f := by
  induction first generalizing last with
  | nil => cases last <;> solve | rfl | exact False.elim ok
  | cons a as ih =>
    cases last with
    | nil => exact False.elim ok
    | cons b bs =>
      obtain ⟨k,q,rest⟩ := ok
      simp only [List.map_cons,List.cons.injEq]
      exact ⟨read a b k q,ih rest⟩

theorem every_sorted_step_relation_preserves_all_finite_graph_observations538
    {g : SortedGraph537 n} {R : Fin n → Fin n → Prop}
    (step : ∀ i j, R i j → SortedNodeStep538 g R i j) :
    ∀ i j, R i j → ObservationallyEqual (sortedToGraph537 g) i j := by
  intro i j rel d
  induction d generalizing i j with
  | zero => rfl
  | succ d ih =>
    have localStep := step i j rel
    cases hi : g i <;> cases hj : g j <;> simp only [SortedNodeStep538,hi,hj] at localStep
    all_goals try exact False.elim localStep
    case ground.ground a b => simp [observe,sortedToGraph537,hi,hj,SortedNode537.node,localStep]
    case nominal.nominal a left b right =>
      obtain ⟨h,edge⟩ := localStep
      have projected := paired_sorted_edges_have_entire_ordered_mapped_lists538
        (f:=fun p => observe (sortedToGraph537 g) d p.2) (fun x y _ pair => ih x.2 y.2 pair) edge
      simp only [observe,sortedToGraph537,hi,hj,SortedNode537.node,List.map_map, Function.comp_def]
      rw [h,projected]

theorem sorted_table_equal_observations_recover_typed_ordered_child_pairs538
    {g : SortedGraph537 n} (closed : ExactSortedClosure537 g)
    {left right : List (Kind × Fin n)}
    (kindLeft : ∀ e ∈ left, (g e.2).kind = e.1)
    (kindRight : ∀ e ∈ right, (g e.2).kind = e.1)
    (all : ∀ d, left.map (fun e => observe (sortedToGraph537 g) d e.2) =
            right.map (fun e => observe (sortedToGraph537 g) d e.2)) :
    SortedEdgeStep538 (ObservationallyEqual (sortedToGraph537 g)) left right := by
  induction left generalizing right with
  | nil =>
    cases right
    · trivial
    · have z := all 0; simp at z
  | cons a as ih =>
    cases right with
    | nil => have z := all 0; simp at z
    | cons b bs =>
      have heads : ObservationallyEqual (sortedToGraph537 g) a.2 b.2 :=
        fun d => (List.cons.inj (all d)).1
      have both := typed_graph_observational_equality_never_identifies_different_channels537
        ((typed_graph_closure_is_exactly_total_and_kind_correct537 g).mpr closed) heads
      rw [kindLeft a (by simp),kindRight b (by simp)] at both
      exact ⟨both,heads,ih (fun e he => kindLeft e (by simp [he]))
        (fun e he => kindRight e (by simp [he])) (fun d => (List.cons.inj (all d)).2)⟩

theorem every_exact_typed_graph_observation_pair_is_a_sorted_step538
    {g : SortedGraph537 n} (closed : ExactSortedClosure537 g) {i j}
    (same : ObservationallyEqual (sortedToGraph537 g) i j) :
    SortedNodeStep538 g (ObservationallyEqual (sortedToGraph537 g)) i j := by
  have ci := closed i
  have cj := closed j
  have one := same 1
  cases hi : g i <;> cases hj : g j <;>
    simp only [hi,hj,completeSortedNode537] at ci cj
  all_goals try contradiction
  all_goals simp only [SortedNodeStep538,hi,hj]
  all_goals simp only [observe,sortedToGraph537,hi,hj,SortedNode537.node] at one
  · exact ground_color_codes_are_injective537 (View.scalar.inj one)
  · cases one
  · cases one
  · refine ⟨(View.nominal.inj one).1,sorted_table_equal_observations_recover_typed_ordered_child_pairs538 closed ci cj ?_⟩
    intro d
    have h := same (d+1)
    simpa only [observe,sortedToGraph537,hi,hj,SortedNode537.node,List.map_map,Function.comp_def] using (View.nominal.inj (by
      simpa only [observe,sortedToGraph537,hi,hj,SortedNode537.node,List.map_map,Function.comp_def] using h)).2

end Yulang.G21OriginalKind535
