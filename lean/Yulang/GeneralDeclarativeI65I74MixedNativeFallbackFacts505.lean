import Yulang.GeneralDeclarativeI65I74FixedMixedHeadCapture505

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Binding)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open G06Scope498

theorem chosen_native_table_has_exact_requested_binder_names505
    (s : GeneralDeclarativeI65.State) (leaves : List Binding)
    (names : List Nat) (table : List (Nat × Capture))
    (checked : readOrderedBinderTable505 s leaves names = some table) :
    table.map Prod.fst = names := by
  induction names generalizing table with
  | nil =>
    have eq : ([] : List (Nat × Capture)) = table := Option.some.inj checked
    subst table; rfl
  | cons n ns ih =>
    unfold readOrderedBinderTable505 at checked
    obtain ⟨c,_,readTail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨rest,yes,eq⟩ := Option.bind_eq_some_iff.mp readTail
    have same : (n,c)::rest = table := Option.some.inj eq
    subst table
    exact congrArg (n :: ·) (ih rest yes)

theorem a_selected_native_binder_keeps_its_capture_under_any_fallback505
    (table : List (Nat × Capture)) (fallback : Nat → Capture)
    (n : Nat) (present : n ∈ table.map Prod.fst) :
    captureWithOrdinaryFallback505 table fallback n = captureFromNativeTable504 table n := by
  induction table with
  | nil => cases present
  | cons front rest ih =>
    obtain ⟨key,selected⟩ := front
    by_cases h : key=n
    · simp only [captureWithOrdinaryFallback505,captureFromNativeTable504,ite_eq_left h]
    · have tail : n ∈ rest.map Prod.fst := (List.mem_cons.mp present).resolve_left (fun eq => h eq.symm)
      simpa only [captureWithOrdinaryFallback505,captureFromNativeTable504,ite_eq_right h] using ih tail

theorem all_chosen_native_leaves_are_supported_under_any_ordinary_fallback505
    {s : GeneralDeclarativeI65.State} {leaves : List Binding} {table : List (Nat × Capture)}
    (picked : readOneNativeBinderAssignment505 s leaves = some table) (fallback : Nat → Capture) :
    ∀ b ∈ leaves, Binding.Source s (captureWithOrdinaryFallback505 table fallback) b := by
  intro b seen
  let n := nativeBindingName504 b
  have names : table.map Prod.fst = (leaves.map nativeBindingName504).eraseDups :=
    chosen_native_table_has_exact_requested_binder_names505 s leaves _ table picked
  have present : n ∈ table.map Prod.fst := by
    rw [names]
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨b,seen,rfl⟩)
  exact (original_binding_depends_only_on_its_own_capture505 (s:=s) b
    (a_selected_native_binder_keeps_its_capture_under_any_fallback505 table fallback n present)).mpr
    (a_picked_native_assignment_supplies_all_original_binding_leaves505 picked b seen)

/-- Exact feasibility of the native phase, independent of how the caller
fills ordinary-only binders. It does not establish the ordinary check. -/
theorem a_feasible_fixed_native_phase_has_one_table_for_every_ordinary_fallback505
    (s : GeneralDeclarativeI65.State) (tasks : List FixedNativeTask505)
    (yes : checkFixedNativeBundle505 s tasks = true) :
    ∃ r, collectFixedNativeBundle505 s tasks = some r ∧
      ∃ table, readOneNativeBinderAssignment505 s r.leaves = some table ∧
        ∀ fallback, Nonempty (FixedNativeBundle505 s (captureWithOrdinaryFallback505 table fallback)
          tasks r.leaves) := by
  cases prepared : collectFixedNativeBundle505 s tasks with
  | none => simp [checkFixedNativeBundle505,prepared] at yes
  | some r =>
    have supported : checkBinderEndpointCapture505 s r.leaves = true := by
      simpa only [checkFixedNativeBundle505,prepared] using yes
    have existsTable : (readOneNativeBinderAssignment505 s r.leaves).isSome = true := by
      rwa [read_native_binder_assignment_has_exact_decision505]
    cases actual : readOneNativeBinderAssignment505 s r.leaves with
    | none => simp [actual] at existsTable
    | some table =>
      exact ⟨r,rfl,table,actual,fun fallback => r.reify _
        (all_chosen_native_leaves_are_supported_under_any_ordinary_fallback505 actual fallback)⟩

theorem failure_of_fixed_mixed_recheck_after_successful_native_phase_is_precisely_the_old_check505
    (s : GeneralDeclarativeI65.State) (as : List Capture) (ps : List Pattern)
    (ws : List G06HeadWire499) (fallback : Nat → Capture)
    (tasks : List FixedNativeTask505)
    (native : nativeTasksOfFixedMixedWires505 s as ps ws = some tasks)
    (r : NativeBindingObligations505 s (fun c => FixedNativeBundle505 s c tasks))
    (prepared : collectFixedNativeBundle505 s tasks = some r)
    (table : List (Nat × Capture))
    (picked : readOneNativeBinderAssignment505 s r.leaves = some table) :
    (readFixedMixedCapture505 s as ps ws fallback).isSome =
      checkG06MixedHeadList499 s (captureWithOrdinaryFallback505 table fallback) as ps ws := by
  simp only [readFixedMixedCapture505,native,prepared,picked,Bind.bind,Option.bind]
  split
  · rename_i yes
    simp [yes]
  · rename_i no
    exact (Bool.eq_false_iff.mpr no).symm

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
