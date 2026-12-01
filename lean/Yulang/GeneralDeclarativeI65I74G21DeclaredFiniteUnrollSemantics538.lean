import Yulang.GeneralDeclarativeI65I74G21DeclaredPointArgumentCompare538

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind Parameter Registry Declaration)
open CommonRecursiveNominalIntervals (Endpoint ContextDerives ArgumentRel ContextArgumentsRel
  context_derives_nominal_exact)
open Core.PresenceGeneration (Comp)
open CommonRoleGraphBisimulation (observe View ObservationallyEqual)

theorem finite_declared_point_unroll_comparison_is_exactly_the_unused_erased_view538
    {g : SortedGraph537 n} {reg : Registry} (closed : ExactSortedClosure537 g)
    (registry : ScopedDeclaredRegistry538 g reg) (m : Nat → Comp Common.model) (d : Nat) :
    ∀ (ctx : Bool) i j, (g i).kind = .value → (g j).kind = .value →
      (ContextDerives reg m ctx (quoteSortedPoint538 g d i) (quoteSortedPoint538 g d j) ↔
        observe (erasedDeclaredGraph538 g reg) d i = observe (erasedDeclaredGraph538 g reg) d j) := by
  induction d with
  | zero =>
    intro ctx i j _ _
    simp [quoteSortedPoint538,observe,ordinary_ground_base_comparison_is_independent_of_assignment538]
  | succ d ih =>
    intro ctx i j vi vj
    rcases closed_sorted_value_is_a_base_or_a_nominal538 closed i vi with ⟨a,hi⟩|⟨k,as,hi⟩ <;>
      rcases closed_sorted_value_is_a_base_or_a_nominal538 closed j vj with ⟨b,hj⟩|⟨l,bs,hj⟩
    · simp only [quoteSortedPoint538,hi,hj,observe,erasedDeclaredGraph538,SortedNode537.node,
        ordinary_ground_base_comparison_is_independent_of_assignment538,View.scalar.injEq]
      exact ⟨fun equal => by rw [equal],fun equal => GroundColor537.valueBase.inj
        (ground_color_codes_are_injective537 equal)⟩
    · obtain ⟨decl,found,_⟩ := registry j l bs hj
      simp only [quoteSortedPoint538,hi,hj,observe,erasedDeclaredGraph538,SortedNode537.node,found]
      constructor <;> intro impossible <;> cases impossible
    · obtain ⟨decl,found,_⟩ := registry i k as hi
      simp only [quoteSortedPoint538,hi,hj,observe,erasedDeclaredGraph538,SortedNode537.node,found]
      constructor <;> intro impossible <;> cases impossible
    · obtain ⟨da,foundA,arityA⟩ := registry i k as hi
      obtain ⟨db,foundB,arityB⟩ := registry j l bs hj
      simp only [quoteSortedPoint538,hi,hj,observe,erasedDeclaredGraph538,foundA,foundB,
        View.nominal.injEq,context_derives_nominal_exact]
      by_cases same : k = l
      · subst l
        have law : da = db := Option.some.inj (foundA.symm.trans foundB)
        subst db
        have childA := closed i
        have childB := closed j
        rw [hi] at childA
        rw [hj] at childB
        simp only [true_and,Option.some.injEq]
        have law := exact_declared_point_argument_comparison_is_ordered_after_ignoring_only_unused538 closed m
          d (quoteSortedPoint538 g d) ih ctx da as bs arityA arityB childA childB
        constructor
        · rintro ⟨_,rfl,cmp⟩; exact law.mp cmp
        · intro cmp; exact ⟨da,rfl,law.mpr cmp⟩
      · simp [same]

def EqualInAllDeclaredUnrolls538 (g : SortedGraph537 n) (reg : Registry) (i j : Fin n) : Prop :=
  ∀ (depth : Nat) (ctx : Bool) (m : Nat → Comp Common.model),
    ContextDerives reg m ctx (quoteSortedPoint538 g depth i) (quoteSortedPoint538 g depth j) ∧
    ContextDerives reg m ctx (quoteSortedPoint538 g depth j) (quoteSortedPoint538 g depth i)

theorem erased_graph_equals_exact_bidirectional_comparison_of_all_finite_declared_unrolls538
    {g : SortedGraph537 n} {reg : Registry} (closed : ExactSortedClosure537 g)
    (registry : ScopedDeclaredRegistry538 g reg) {i j : Fin n}
    (vi : (g i).kind = .value) (vj : (g j).kind = .value) :
    ObservationallyEqual (erasedDeclaredGraph538 g reg) i j ↔ EqualInAllDeclaredUnrolls538 g reg i j := by
  constructor
  · intro same d ctx m
    have bridge := finite_declared_point_unroll_comparison_is_exactly_the_unused_erased_view538 closed registry m d
    exact ⟨(bridge ctx i j vi vj).mpr (same d),(bridge ctx j i vj vi).mpr (same d).symm⟩
  · intro eq d
    let m : Nat → Comp Common.model := fun _ => (.base .unit,Common.rowEmpty)
    have bridge := finite_declared_point_unroll_comparison_is_exactly_the_unused_erased_view538 closed registry m d
    exact (bridge false i j vi vj).mp (eq d false m).1

end Yulang.G21OriginalKind535
