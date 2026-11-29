import Yulang.GeneralDeclarativeI65I74ProjectionPinnedNative506

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Binding)
open GeneralDeclarativeWhere319 (Capture)
open G06Scope498

def readPinnedBinderTableOn506 (s : GeneralDeclarativeI65.State) (leaves : List Binding)
    (pins : EndpointPins506) (fallback : Nat → Capture) : List Nat → Option (List (Nat × Capture))
  | [] => some []
  | n::ns => do
    let found ← readPinnedBinder506 s leaves pins fallback n
    let tail ← readPinnedBinderTableOn506 s leaves pins fallback ns
    pure ((n,found)::tail)

def readPinnedBinderTable506 (s : GeneralDeclarativeI65.State) (leaves : List Binding)
    (pins : EndpointPins506) (fallback : Nat → Capture) : Option (List (Nat × Capture)) :=
  readPinnedBinderTableOn506 s leaves pins fallback (leaves.map nativeBindingName504).eraseDups

/-- The selected table has exactly the requested names, and its first matching
entry is a successful read for that same name. Outside names use the fallback. -/
theorem read_pinned_table_recovers_every_named_binder506
    (s : GeneralDeclarativeI65.State) (leaves : List Binding)
    (pins : EndpointPins506) (fallback : Nat → Capture)
    (ns : List Nat) (table : List (Nat × Capture))
    (read : readPinnedBinderTableOn506 s leaves pins fallback ns = some table) :
    table.map Prod.fst = ns ∧ ∀ n ∈ ns, readPinnedBinder506 s leaves pins fallback n =
      some (captureWithOrdinaryFallback505 table fallback n) := by
  induction ns generalizing table with
  | nil =>
    have eq : ([] : List (Nat × Capture)) = table := Option.some.inj read
    subst table
    exact ⟨rfl,fun _ h => by cases h⟩
  | cons n ns ih =>
    unfold readPinnedBinderTableOn506 at read
    obtain ⟨c,source,more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨tail,tailRead,eq⟩ := Option.bind_eq_some_iff.mp more
    have eq' : (n,c)::tail = table := Option.some.inj eq
    subst table
    obtain ⟨domain,all⟩ := ih tail tailRead
    refine ⟨congrArg (n :: ·) domain,?_⟩
    intro k present
    by_cases h : n=k
    · subst k
      simpa [captureWithOrdinaryFallback505] using source
    · have used : k ∈ ns := (List.mem_cons.mp present).resolve_left (fun he => h he.symm)
      simpa only [captureWithOrdinaryFallback505,ite_eq_right h] using all k used

def NativeCompatiblePins506 (leaves : List Binding) (pins : EndpointPins506)
    (c : Nat → Capture) : Prop :=
  ∀ n ∈ leaves.map nativeBindingName504, ∀ upper key,
    pins upper n = some key → endpointProjection506 upper (c n) = key

theorem read_pinned_native_table_supplies_every_original_leaf_and_preserves_requested_endpoints506
    {s : GeneralDeclarativeI65.State} {leaves : List Binding} {pins : EndpointPins506}
    {fallback : Nat → Capture} {table : List (Nat × Capture)}
    (read : readPinnedBinderTable506 s leaves pins fallback = some table) :
    let c := captureWithOrdinaryFallback505 table fallback
    (∀ b ∈ leaves, Binding.Source s c b) ∧ NativeCompatiblePins506 leaves pins c ∧
      (∀ n, (c n).center = (fallback n).center) ∧
      table.map Prod.fst = (leaves.map nativeBindingName504).eraseDups := by
  let c := captureWithOrdinaryFallback505 table fallback
  have facts := read_pinned_table_recovers_every_named_binder506 s leaves pins fallback _ table read
  have atBinder (n : Nat) (used : n ∈ leaves.map nativeBindingName504) :=
    read_pinned_binder_preserves_sources_center_and_pins506 (facts.2 n (List.mem_eraseDups.mpr used))
  refine ⟨?_,?_,?_,facts.1⟩
  · intro b seen
    let n := nativeBindingName504 b
    have used : n ∈ leaves.map nativeBindingName504 := List.mem_map.mpr ⟨b,seen,rfl⟩
    have spec := (checkOneBinderCapture505_exact s leaves n (c n)).mp (atBinder n used).1
    exact (original_binding_depends_only_on_its_own_capture505 b
      (c:=c) (d:=fun _ => c n) rfl).mpr (spec b seen rfl)
  · exact fun n used => (atBinder n used).2.2
  · intro n
    by_cases used : n ∈ leaves.map nativeBindingName504
    · exact (atBinder n used).2.1
    · have miss : n ∉ table.map Prod.fst := by rw [facts.1,List.mem_eraseDups]; exact used
      exact congrArg Capture.center
        (capture_falls_back_only_when_the_binder_is_not_selected505 table fallback n miss)

theorem factored_pinned_table_search_is_exact_for_all_original_ordered_leaves506
    (s : GeneralDeclarativeI65.State) (leaves : List Binding)
    (pins : EndpointPins506) (fallback : Nat → Capture) :
    (readPinnedBinderTable506 s leaves pins fallback).isSome = true ↔
      ∃ c, (∀ b ∈ leaves, Binding.Source s c b) ∧ NativeCompatiblePins506 leaves pins c := by
  constructor
  · intro yes
    cases real : readPinnedBinderTable506 s leaves pins fallback with
    | none => simp [real] at yes
    | some table =>
      have h := read_pinned_native_table_supplies_every_original_leaf_and_preserves_requested_endpoints506 real
      exact ⟨captureWithOrdinaryFallback505 table fallback,h.1,h.2.1⟩
  · rintro ⟨c,src,respects⟩
    unfold readPinnedBinderTable506
    have canRead : ∀ n ∈ (leaves.map nativeBindingName504).eraseDups,
        (readPinnedBinder506 s leaves pins fallback n).isSome = true := by
      intro n seen
      have used := List.mem_eraseDups.mp seen
      exact compatible_native_sources_make_the_named_binder_read_succeed506
        s leaves pins fallback c n used src (respects n used)
    generalize (leaves.map nativeBindingName504).eraseDups = ns at canRead ⊢
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      have this := canRead n List.mem_cons_self
      have rest := ih (fun k seen => canRead k (List.mem_cons_of_mem _ seen))
      cases front : readPinnedBinder506 s leaves pins fallback n
      · simp [front] at this
      cases tail : readPinnedBinderTableOn506 s leaves pins fallback ns
      · simp [tail] at rest
      · simp [readPinnedBinderTableOn506,front,tail,Bind.bind,Option.bind]

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
