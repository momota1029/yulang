import Yulang.GeneralDeclarativeI65I74I107CountedPaths551

namespace Yulang.I107FixedGoals550
open CommonDeclaredNominalInspection (Registry)
open CommonRecursiveNominalIntervals (Endpoint)

theorem equality_runs_compose551
    {table : Registry} {m : Assignment550} {x y z}
    (p : EqualityRun551 table m x y) (q : EqualityRun551 table m y z) :
    EqualityRun551 table m x z := by
  induction p with
  | nil => exact q
  | cons edge tail ih => exact .cons edge (ih q)

theorem equality_runs_reverse551
    {table : Registry} {m : Assignment550} {x y}
    (p : EqualityRun551 table m x y) : EqualityRun551 table m y x := by
  induction p with
  | nil => exact .nil _
  | cons edge tail ih =>
    exact equality_runs_compose551 ih (.cons ⟨edge.2,edge.1⟩ (.nil _))

theorem counted_walk_prepend_equality_run551
    {table : Registry} {m : Assignment550} {extra : Endpoint Nat → Endpoint Nat → Prop}
    {x y z n} (p : EqualityRun551 table m x y) (q : CountedDeclaredWalk551 table m extra n y z) :
    CountedDeclaredWalk551 table m extra n x z := by
  cases q with
  | done eq => exact .done (equality_runs_compose551 p eq)
  | take eq step rest => exact .take (equality_runs_compose551 p eq) step rest

theorem counted_walk_append_equality_run551
    {table : Registry} {m : Assignment550} {extra : Endpoint Nat → Endpoint Nat → Prop}
    {x y z n} (p : CountedDeclaredWalk551 table m extra n x y) (q : EqualityRun551 table m y z) :
    CountedDeclaredWalk551 table m extra n x z := by
  induction p with
  | done eq => exact .done (equality_runs_compose551 eq q)
  | take eq step rest ih => exact .take eq step (ih q)

/-- An independent finite presentation, not a producer from arbitrary source.
Support must be closed under all declared equality and original strict moves.
A finite edge has an original structural edge, with equality at both ends. -/
structure FixedModelQuotientCover551 (table : Registry) (m : Assignment550)
    (extra : Endpoint Nat → Endpoint Nat → Prop) (n : Nat) where
  support : Endpoint Nat → Prop
  key : Endpoint Nat → Fin n
  repr : Fin n → Endpoint Nat
  edge : Fin n → Fin n → Bool
  same_stays : ∀ {x y}, support x → DeclaredSame table m x y → support y
  strict_stays : ∀ {x y}, support x → (ActiveNativeChild table x y ∨ extra x y) → support y
  same_key : ∀ {x y}, support x → DeclaredSame table m x y → key x = key y
  to_repr : ∀ {x}, support x → EqualityRun551 table m x (repr (key x))
  strict_to_edge : ∀ {x y}, support x → (ActiveNativeChild table x y ∨ extra x y) →
    edge (key x) (key y) = true
  edge_to_strict : ∀ {i j}, edge i j = true → ∃ x y,
    EqualityRun551 table m (repr i) x ∧ (ActiveNativeChild table x y ∨ extra x y) ∧
    EqualityRun551 table m y (repr j)

inductive FinStrictWalk551 {n : Nat} (edge : Fin n → Fin n → Bool) :
    Nat → Fin n → Fin n → Prop where
  | nil (i) : FinStrictWalk551 edge 0 i i
  | step {i j k count} : edge i j = true → FinStrictWalk551 edge count j k →
      FinStrictWalk551 edge (count+1) i k

theorem declared_equality_run_preserves_support_and_key551
    {table : Registry} {m : Assignment550} {extra : Endpoint Nat → Endpoint Nat → Prop} {n}
    (cover : FixedModelQuotientCover551 table m extra n) {x y}
    (p : EqualityRun551 table m x y) (safe : cover.support x) :
    cover.support y ∧ cover.key x = cover.key y := by
  induction p with
  | nil => exact ⟨safe,rfl⟩
  | cons same tail ih =>
    obtain ⟨safeY,keyY⟩ := ih (cover.same_stays safe same)
    exact ⟨safeY,(cover.same_key safe same).trans keyY⟩

theorem an_original_counted_walk_maps_to_the_finite_cover_at_the_same_length551
    {table : Registry} {m : Assignment550} {extra : Endpoint Nat → Endpoint Nat → Prop} {n}
    (cover : FixedModelQuotientCover551 table m extra n) {x z count}
    (p : CountedDeclaredWalk551 table m extra count x z) (safe : cover.support x) :
    FinStrictWalk551 cover.edge count (cover.key x) (cover.key z) := by
  induction p with
  | done eq =>
    obtain ⟨_,same⟩ := declared_equality_run_preserves_support_and_key551 cover eq safe
    rw [same]
    exact .nil _
  | take frontEq step rest ih =>
    obtain ⟨safeHere,same⟩ := declared_equality_run_preserves_support_and_key551 cover frontEq safe
    rw [same]
    exact .step (cover.strict_to_edge safeHere step) (ih (cover.strict_stays safeHere step))

theorem a_finite_walk_lifts_to_the_same_original_count_between_representatives551
    {table : Registry} {m : Assignment550} {extra : Endpoint Nat → Endpoint Nat → Prop} {n}
    (cover : FixedModelQuotientCover551 table m extra n)
    {i j count} (p : FinStrictWalk551 cover.edge count i j) :
    CountedDeclaredWalk551 table m extra count (cover.repr i) (cover.repr j) := by
  induction p with
  | nil i => exact .done (.nil _)
  | step edge tail ih =>
    obtain ⟨x,y,before,strict,after⟩ := cover.edge_to_strict edge
    exact .take before strict (counted_walk_prepend_equality_run551 after ih)

theorem a_finite_cover_cycle_iff_the_original_strict_return_in_the_same_model551
    {table : Registry} {m : Assignment550} {extra : Endpoint Nat → Endpoint Nat → Prop} {n}
    (cover : FixedModelQuotientCover551 table m extra n) (root : Endpoint Nat)
    (known : cover.support root) :
    (∃ k, FinStrictWalk551 cover.edge (k+1) (cover.key root) (cover.key root)) ↔
    DeclaredStrictReturn table m extra root := by
  rw [a_declared_return_is_exactly_a_cycle_with_positive_original_edge_count551]
  constructor
  · rintro ⟨k,walk⟩
    have atRepr := a_finite_walk_lifts_to_the_same_original_count_between_representatives551 cover walk
    have frontEq := cover.to_repr known
    exact ⟨k,counted_walk_append_equality_run551 (counted_walk_prepend_equality_run551 frontEq atRepr)
      (equality_runs_reverse551 frontEq)⟩
  · rintro ⟨k,walk⟩
    exact ⟨k,an_original_counted_walk_maps_to_the_finite_cover_at_the_same_length551 cover walk known⟩

end Yulang.I107FixedGoals550
