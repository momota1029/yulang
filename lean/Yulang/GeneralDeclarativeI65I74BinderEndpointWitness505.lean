import Yulang.GeneralDeclarativeI65I74BinderEndpointNativeWindow505

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Binding)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open CommonRecursiveNominalIntervals (Endpoint)
open G06Scope498

/-- Select the first individually valid endpoints in original support order.
This produces one concrete certificate, not a language-level capture choice. -/
def readOneBinderEnds505 (s : GeneralDeclarativeI65.State) (leaves : List Binding)
    (binder : Nat) : Option Capture := do
  let l ← (nativeBoundKeys504 s).find? (checkOneBinderEnd505 s leaves false binder)
  let u ← (nativeBoundKeys504 s).find? (checkOneBinderEnd505 s leaves true binder)
  pure ⟨l,0,u⟩

theorem picked_binder_ends_supply_its_real_source_leaves505
    {s : GeneralDeclarativeI65.State} {leaves : List Binding} {binder : Nat} {c : Capture}
    (picked : readOneBinderEnds505 s leaves binder = some c) :
    ∀ b ∈ leaves, nativeBindingName504 b = binder → Binding.Source s (fun _ => c) b := by
  unfold readOneBinderEnds505 at picked
  obtain ⟨l,rl,picked⟩ := Option.bind_eq_some_iff.mp picked
  obtain ⟨u,ru,eq⟩ := Option.bind_eq_some_iff.mp picked
  have cEq : (⟨l,0,u⟩ : Capture) = c := Option.some.inj eq
  subst c
  apply (checkOneBinderCapture505_exact s leaves binder _).mp
  rw [a_binder_group_shares_a_single_key_at_each_end505,Bool.and_eq_true_iff]
  exact ⟨List.find?_some rl,List.find?_some ru⟩

theorem read_one_binder_exists_exactly_when_both_end_filters_pass505
    (s : GeneralDeclarativeI65.State) (leaves : List Binding) (binder : Nat) :
    (readOneBinderEnds505 s leaves binder).isSome =
      ((nativeBoundKeys504 s).any (checkOneBinderEnd505 s leaves false binder) &&
       (nativeBoundKeys504 s).any (checkOneBinderEnd505 s leaves true binder)) := by
  simp only [←List.isSome_find?]
  cases l : (nativeBoundKeys504 s).find? (checkOneBinderEnd505 s leaves false binder) <;>
    cases u : (nativeBoundKeys504 s).find? (checkOneBinderEnd505 s leaves true binder) <;>
    simp [readOneBinderEnds505,l,u,Bind.bind,Option.bind]

def readOrderedBinderTable505 (s : GeneralDeclarativeI65.State) (leaves : List Binding) :
    List Nat → Option (List (Nat × Capture))
  | [] => some []
  | n::ns => do
    let c ← readOneBinderEnds505 s leaves n
    let rest ← readOrderedBinderTable505 s leaves ns
    pure ((n,c)::rest)

theorem a_picked_native_table_uses_each_named_binders_own_selection505
    (s : GeneralDeclarativeI65.State) (leaves : List Binding) (ns : List Nat)
    (table : List (Nat × Capture))
    (read : readOrderedBinderTable505 s leaves ns = some table) :
    ∀ n ∈ ns, readOneBinderEnds505 s leaves n = some (captureFromNativeTable504 table n) := by
  induction ns generalizing table with
  | nil => intro _ h; cases h
  | cons name rest ih =>
    unfold readOrderedBinderTable505 at read
    obtain ⟨c,picked,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨tail,suffix,eq⟩ := Option.bind_eq_some_iff.mp read
    have eq' : (name,c)::tail = table := Option.some.inj eq
    subst table
    intro n present
    by_cases same : name=n
    · subst n
      simpa [captureFromNativeTable504] using picked
    · have inside := (List.mem_cons.mp present).resolve_left (fun eq => same eq.symm)
      simpa [captureFromNativeTable504,same] using ih _ suffix n inside

def readOneNativeBinderAssignment505 (s : GeneralDeclarativeI65.State) (leaves : List Binding) :
    Option (List (Nat × Capture)) :=
  readOrderedBinderTable505 s leaves (leaves.map nativeBindingName504).eraseDups

theorem a_picked_native_assignment_supplies_all_original_binding_leaves505
    {s : GeneralDeclarativeI65.State} {leaves : List Binding} {table : List (Nat × Capture)}
    (picked : readOneNativeBinderAssignment505 s leaves = some table) :
    ∀ b ∈ leaves, Binding.Source s (captureFromNativeTable504 table) b := by
  intro b hb
  let n := nativeBindingName504 b
  have own : n ∈ (leaves.map nativeBindingName504).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨b,hb,rfl⟩)
  have read := a_picked_native_table_uses_each_named_binders_own_selection505 s leaves _ table picked n own
  have supported := picked_binder_ends_supply_its_real_source_leaves505 read b hb rfl
  exact (original_binding_depends_only_on_its_own_capture505 (s:=s) b
    (c:=captureFromNativeTable504 table) (d:=fun _ => captureFromNativeTable504 table n)
    (show captureFromNativeTable504 table n = captureFromNativeTable504 table n from rfl)).mpr supported

theorem read_native_binder_assignment_has_exact_decision505
    (s : GeneralDeclarativeI65.State) (leaves : List Binding) :
    (readOneNativeBinderAssignment505 s leaves).isSome = checkBinderEndpointCapture505 s leaves := by
  unfold readOneNativeBinderAssignment505 checkBinderEndpointCapture505
  generalize (leaves.map nativeBindingName504).eraseDups = ns
  induction ns with
  | nil => rfl
  | cons n rest ih =>
    rw [List.all_cons,←read_one_binder_exists_exactly_when_both_end_filters_pass505]
    cases a : readOneBinderEnds505 s leaves n <;>
      cases b : readOrderedBinderTable505 s leaves rest <;>
      simp [readOrderedBinderTable505,a,b,←ih,Bind.bind,Option.bind]

/-- On success the first locally-valid assignment is replayed exactly once
through the pre-existing original dependent checker. -/
def replayOneBinderEndpointNative505 (s : GeneralDeclarativeI65.State) (ctx : Bool)
    (p : Pattern) (lo hi : Endpoint Nat) :
    Option (Σ c : Nat → Capture, Σ bs : List Binding, DeepRead s c ctx p lo hi bs) := do
  let r ← collectNativeObligations505 s (2*nativePatternMass504 p+2) ctx p lo hi
  let table ← readOneNativeBinderAssignment505 s r.leaves
  let capture := captureFromNativeTable504 table
  let read ← replayG06Deep499 s capture (2*nativePatternMass504 p+2) ctx p lo hi
  pure ⟨capture,read.1,read.2⟩

theorem replay_one_binder_endpoint_has_exact_original_decision505
    (s : GeneralDeclarativeI65.State) (ctx : Bool) (p : Pattern) (lo hi : Endpoint Nat) :
    (replayOneBinderEndpointNative505 s ctx p lo hi).isSome =
      checkNativeByBinderEnds505 s ctx p lo hi := by
  cases layout : collectNativeObligations505 s (2*nativePatternMass504 p+2) ctx p lo hi with
  | none => simp [replayOneBinderEndpointNative505,checkNativeByBinderEnds505,layout,Bind.bind,Option.bind]
  | some r =>
    simp only [checkNativeByBinderEnds505,layout]
    rw [←read_native_binder_assignment_has_exact_decision505]
    cases assignment : readOneNativeBinderAssignment505 s r.leaves with
    | none => simp [replayOneBinderEndpointNative505,layout,assignment,Bind.bind,Option.bind]
    | some table =>
      obtain ⟨actual⟩ := r.reify _ (a_picked_native_assignment_supplies_all_original_binding_leaves505 assignment)
      obtain ⟨d,ran⟩ := exact_native_deep_read_replays_with_pattern_fuel504 actual _ (Nat.le_refl _)
      simp [replayOneBinderEndpointNative505,layout,assignment,ran,Bind.bind,Option.bind]

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
