import Yulang.GeneralDeclarativeI65I74G18CanonicalPort532

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
open WhereAssociated432 (ActualForestTraceAt432)

private def takeTraceNode532 (support children : Nat) : Nat := 1 + support + children
private def takeOtherNode532 (support : Nat) : Nat := 1 + support

/-- Counts the supplied proof forest, not compiler work, raw graph size,
or all potential expansions. An actual original child or prior support
entry is a strictly smaller fragment of that finite object. -/
noncomputable def suppliedTraceNodes532 {R : SourcePrimitives} {s : State} {q t e}
    (x : SourceTrace R s q t e) : Nat :=
  SourceTrace.rec (R := R) (s := s)
    (motive_1 := fun _ _ _ _ => Nat)
    (motive_2 := fun _ _ _ => Nat)
    (motive_3 := fun _ _ => Nat)
    (fun _ => 1) (fun _ _ _ _ n => takeOtherNode532 n)
    (fun _ _ _ _ _ s k => takeTraceNode532 s k)
    0 (fun _ _ a b => a+b) 0 (fun _ _ _ _ a b => a+b) x

noncomputable def suppliedWhereNodes532 {R : SourcePrimitives} {s : State} {qs ts}
    (x : WhereForest R s qs ts) : Nat :=
  WhereForest.rec (R := R) (s := s)
    (motive_1 := fun _ _ _ _ => Nat)
    (motive_2 := fun _ _ _ => Nat)
    (motive_3 := fun _ _ => Nat)
    (fun _ => 1) (fun _ _ _ _ n => takeOtherNode532 n)
    (fun _ _ _ _ _ s k => takeTraceNode532 s k)
    0 (fun _ _ a b => a+b) 0 (fun _ _ _ _ a b => a+b) x

noncomputable def suppliedSupportNodes532 {R : SourcePrimitives} {s : State} {needs}
    (x : SupportForest R s needs) : Nat :=
  SupportForest.rec (R := R) (s := s)
    (motive_1 := fun _ _ _ _ => Nat)
    (motive_2 := fun _ _ _ => Nat)
    (motive_3 := fun _ _ => Nat)
    (fun _ => 1) (fun _ _ _ _ n => takeOtherNode532 n)
    (fun _ _ _ _ _ s k => takeTraceNode532 s k)
    0 (fun _ _ a b => a+b) 0 (fun _ _ _ _ a b => a+b) x

theorem original_where_child_count_is_bounded_by_its_own_forest532
    {R : SourcePrimitives} {s : State} {qs ts i q t e}
    {forest : WhereForest R s qs ts} {tr : SourceTrace R s q t (some e)}
    (hit : ActualForestTraceAt432 R s forest i tr) :
    suppliedTraceNodes532 tr ≤ suppliedWhereNodes532 forest := by
  induction hit with
  | here child rest =>
    change suppliedTraceNodes532 child ≤ suppliedTraceNodes532 child + suppliedWhereNodes532 rest
    exact Nat.le_add_right ..
  | there first earlier ih =>
    change _ ≤ suppliedTraceNodes532 first + suppliedWhereNodes532 _
    exact Nat.le_trans ih (Nat.le_add_left ..)

theorem original_completed_support_index_does_not_add_a_new_derivation532
    {R : SourcePrimitives} {s : State} {needs} (forest : SupportForest R s needs)
    (i : Nat) {need : OutputNeed s} (hit : needs[i]? = some need) :
    suppliedTraceNodes532 (forest.atOriginal i hit).source ≤ suppliedSupportNodes532 forest := by
  induction i generalizing needs with
  | zero =>
    cases forest with
    | nil => simp at hit
    | cons first complete same rest =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
      subst need
      change suppliedTraceNodes532 first ≤ suppliedTraceNodes532 first + suppliedSupportNodes532 rest
      exact Nat.le_add_right ..
  | succ i ih =>
    cases forest with
    | nil => simp at hit
    | cons first complete same rest =>
      change suppliedTraceNodes532 (rest.atOriginal i (by simpa using hit)).source ≤
        suppliedTraceNodes532 first + suppliedSupportNodes532 rest
      exact Nat.le_trans (ih rest (by simpa using hit)) (Nat.le_add_left ..)

theorem nontrivial_where_route_is_strictly_subordinate_to_the_actual_completed_root532
    {R : SourcePrimitives} {s : State} {q t e k kt ke path}
    {root : SourceTrace R s q t (some e)} {leaf : SourceTrace R s k kt (some ke)}
    (inScope : CompletedWherePath532 R s root path leaf) :
    suppliedTraceNodes532 leaf ≤ suppliedTraceNodes532 root ∧
      (path ≠ [] → suppliedTraceNodes532 leaf < suppliedTraceNodes532 root) := by
  induction inScope with
  | here => exact ⟨Nat.le_refl _,fun impossible => (impossible rfl).elim⟩
  | @step q t e k kt ke l lt le i rest root first leaf atChild tail ih =>
    cases root with
    | selected _ _ _ support kids =>
      change ActualForestTraceAt432 R s kids i first at atChild
      have bnd := original_where_child_count_is_bounded_by_its_own_forest532 atChild
      have lt : suppliedTraceNodes532 leaf < suppliedTraceNodes532
          (.selected e ‹¬ RootCycle s q› ‹R.elected s q e _› support kids) := by
        change suppliedTraceNodes532 leaf < 1 + suppliedSupportNodes532 support + suppliedWhereNodes532 kids
        have := ih.1
        omega
      exact ⟨Nat.le_of_lt lt,fun _ => lt⟩

end Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
