import Yulang.GeneralDeclarativeI65I74SeparatedMixedCapture506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Binding ValueBind RowBind)
open GeneralDeclarativeWhere319 (Capture)
open G06Scope498

abbrev EndpointPins506 := Bool → Nat → Option Nat

def endpointProjection506 (upper : Bool) (cap : Capture) : Nat :=
  if upper then cap.upper else cap.lower

/-- With a specified key there is no search; otherwise search only that end's old keys. -/
def readPinnedNativeEnd506 (s : GeneralDeclarativeI65.State) (leaves : List Binding)
    (pin : Option Nat) (upper : Bool) (n : Nat) : Option Nat :=
  match pin with
  | some key => if checkOneBinderEnd505 s leaves upper n key then some key else none
  | none => (nativeBoundKeys504 s).find? (checkOneBinderEnd505 s leaves upper n)

theorem read_pinned_end_returns_only_original_checks_and_the_pinned_key506
    (s : GeneralDeclarativeI65.State) (leaves : List Binding)
    (pin : Option Nat) (upper : Bool) (n key : Nat)
    (read : readPinnedNativeEnd506 s leaves pin upper n = some key) :
    checkOneBinderEnd505 s leaves upper n key = true ∧ ∀ k, pin = some k → key = k := by
  cases pin with
  | none => exact ⟨List.find?_some read, fun _ h => by contradiction⟩
  | some k =>
    cases good : checkOneBinderEnd505 s leaves upper n k with
    | false => simp [readPinnedNativeEnd506,good] at read
    | true =>
      have eq : k = key := by simpa [readPinnedNativeEnd506,good] using read
      subst key
      exact ⟨good,fun _ h => Option.some.inj h⟩

theorem any_valid_compatible_key_in_old_support_makes_the_end_read_succeed506
    (s : GeneralDeclarativeI65.State) (leaves : List Binding) (pin : Option Nat)
    (upper : Bool) (n key : Nat)
    (support : key ∈ nativeBoundKeys504 s)
    (good : checkOneBinderEnd505 s leaves upper n key = true)
    (respects : ∀ k, pin = some k → key = k) :
    (readPinnedNativeEnd506 s leaves pin upper n).isSome = true := by
  cases pin with
  | none =>
    rw [readPinnedNativeEnd506,List.isSome_find?]
    exact List.any_eq_true.mpr ⟨key,support,good⟩
  | some k =>
    have eq := respects k rfl
    subst k
    simp [readPinnedNativeEnd506,good]

private theorem real_binding_endpoints_are_old_keys506 {s : GeneralDeclarativeI65.State}
    {c : Nat → Capture} (b : Binding) (src : Binding.Source s c b) :
    (c (nativeBindingName504 b)).lower ∈ nativeBoundKeys504 s ∧
      (c (nativeBindingName504 b)).upper ∈ nativeBoundKeys504 s := by
  cases b with
  | value n lo hi =>
    change ValueBind s (c n) lo hi at src
    exact ⟨List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_,src.1,rfl⟩),
      List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_,src.3,rfl⟩)⟩
  | row n lo hi =>
    change RowBind s (c n) lo hi at src
    exact ⟨List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_,src.1,rfl⟩),
      List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_,src.3,rfl⟩)⟩

def readPinnedBinder506 (s : GeneralDeclarativeI65.State) (leaves : List Binding)
    (pins : EndpointPins506) (fallback : Nat → Capture) (n : Nat) : Option Capture := do
  let low ← readPinnedNativeEnd506 s leaves (pins false n) false n
  let high ← readPinnedNativeEnd506 s leaves (pins true n) true n
  pure ⟨low,(fallback n).center,high⟩

theorem read_pinned_binder_preserves_sources_center_and_pins506
    {s : GeneralDeclarativeI65.State} {leaves : List Binding}
    {pins : EndpointPins506} {fallback : Nat → Capture} {n : Nat} {c : Capture}
    (picked : readPinnedBinder506 s leaves pins fallback n = some c) :
    checkOneBinderCapture505 s leaves n c = true ∧ c.center = (fallback n).center ∧
      (∀ upper key, pins upper n = some key → endpointProjection506 upper c = key) := by
  unfold readPinnedBinder506 at picked
  obtain ⟨l,low,rest⟩ := Option.bind_eq_some_iff.mp picked
  obtain ⟨u,high,eq⟩ := Option.bind_eq_some_iff.mp rest
  have same : (⟨l,(fallback n).center,u⟩ : Capture) = c := Option.some.inj eq
  subst c
  have hlo := read_pinned_end_returns_only_original_checks_and_the_pinned_key506 s leaves _ _ _ _ low
  have hhi := read_pinned_end_returns_only_original_checks_and_the_pinned_key506 s leaves _ _ _ _ high
  refine ⟨?_,rfl,?_⟩
  · rw [a_binder_group_shares_a_single_key_at_each_end505,Bool.and_eq_true_iff]
    exact ⟨hlo.1,hhi.1⟩
  · intro upper key pin
    cases upper
    · exact hlo.2 _ pin
    · exact hhi.2 _ pin

theorem compatible_native_sources_make_the_named_binder_read_succeed506
    (s : GeneralDeclarativeI65.State) (leaves : List Binding) (pins : EndpointPins506)
    (fallback c : Nat → Capture) (n : Nat) (used : n ∈ leaves.map nativeBindingName504)
    (src : ∀ b ∈ leaves, Binding.Source s c b)
    (respects : ∀ upper key, pins upper n = some key → endpointProjection506 upper (c n) = key) :
    (readPinnedBinder506 s leaves pins fallback n).isSome = true := by
  have each : checkOneBinderCapture505 s leaves n (c n) = true := by
    apply (checkOneBinderCapture505_exact s leaves n (c n)).mpr
    intro b seen h
    exact (original_binding_depends_only_on_its_own_capture505 b
      (c:=c) (d:=fun _ => c n) (show c (nativeBindingName504 b) = c n by rw [h])).mp (src b seen)
  rw [a_binder_group_shares_a_single_key_at_each_end505,Bool.and_eq_true_iff] at each
  obtain ⟨b,seen,origin⟩ := List.mem_map.mp used
  have available := real_binding_endpoints_are_old_keys506 b (src b seen)
  rw [origin] at available
  have low := any_valid_compatible_key_in_old_support_makes_the_end_read_succeed506
    s leaves (pins false n) false n (c n).lower available.1 each.1 (respects false)
  have high := any_valid_compatible_key_in_old_support_makes_the_end_read_succeed506
    s leaves (pins true n) true n (c n).upper available.2 each.2 (respects true)
  cases hl : readPinnedNativeEnd506 s leaves (pins false n) false n
  · simp [hl] at low
  cases hh : readPinnedNativeEnd506 s leaves (pins true n) true n
  · simp [hh] at high
  · simp [readPinnedBinder506,hl,hh,Bind.bind,Option.bind]

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
