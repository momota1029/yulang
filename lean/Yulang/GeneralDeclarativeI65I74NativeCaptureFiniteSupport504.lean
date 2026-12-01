import Yulang.GeneralDeclarativeI65I74NativeDeepShape504

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Binding ValueBind RowBind)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open CommonRecursiveNominalIntervals (Endpoint)
open PresenceNormalForm (Atom)
open G06Scope498

private theorem agreement_on_left_bindings504 {s} {capture : Nat → Capture} {as bs : List Binding}
    (h : ∀ b ∈ as ++ bs, Binding.Source s capture b) : ∀ b ∈ as, Binding.Source s capture b :=
  fun b seen => h b (List.mem_append_left _ seen)

private theorem agreement_on_right_bindings504 {s} {capture : Nat → Capture} {as bs : List Binding}
    (h : ∀ b ∈ as ++ bs, Binding.Source s capture b) : ∀ b ∈ bs, Binding.Source s capture b :=
  fun b seen => h b (List.mem_append_right _ seen)

/-- The entire ordered list stays fixed. The new capture must provide
each literal value/row obligation of this exact read; no two reads may
silently choose different captures for the same binder. -/
theorem original_native_read_can_change_capture_when_all_its_same_bindings_are_preserved504
    {s : GeneralDeclarativeI65.State} {capture replacement : Nat → Capture}
    {ctx : Bool} {p : Pattern} {lo hi : Endpoint Nat} {found : List Binding}
    (d : DeepRead s capture ctx p lo hi found)
    (agrees : ∀ b ∈ found, Binding.Source s replacement b) :
    Nonempty (DeepRead s replacement ctx p lo hi found) := by
  apply DeepRead.rec
    (motive_1 := fun ctx p lo hi found _ => (∀ b ∈ found, Binding.Source s replacement b) →
      Nonempty (DeepRead s replacement ctx p lo hi found))
    (motive_2 := fun ctx params ps lo hi found _ => (∀ b ∈ found, Binding.Source s replacement b) →
      Nonempty (DeepArguments s replacement ctx params ps lo hi found))
    (motive_3 := fun ctx param p lo hi found _ => (∀ b ∈ found, Binding.Source s replacement b) →
      Nonempty (DeepArgument s replacement ctx param p lo hi found))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ d agrees
  · intro n l h ctx old lookup
    exact ⟨.bind (lookup _ List.mem_cons_self)⟩
  · intro ctx ls hs found k ps params use names mode old ih lookup
    obtain ⟨new⟩ := ih lookup
    exact ⟨.nominal use names mode new⟩
  · intro ctx _
    exact ⟨.nil⟩
  · intro ctx param pat a b found params ps ls hs later head tail ihH ihT lookup
    obtain ⟨head'⟩ := ihH (agreement_on_left_bindings504 lookup)
    obtain ⟨tail'⟩ := ihT (agreement_on_right_bindings504 lookup)
    exact ⟨.cons head' tail'⟩
  · intro ctx pat a b found _ ih lookup
    obtain ⟨read⟩ := ih lookup
    exact ⟨.covariantValue read⟩
  · intro ctx pat a b found _ ih lookup
    obtain ⟨read⟩ := ih lookup
    exact ⟨.contravariantValue read⟩
  · intro ctx pat left right a b _ _ ihL ihR lookup
    obtain ⟨read⟩ := ihL (agreement_on_left_bindings504 lookup)
    obtain ⟨other⟩ := ihR (agreement_on_right_bindings504 lookup)
    exact ⟨.invariantValue read other⟩
  · intro p ctx a b cover _
    exact ⟨.unusedValue cover⟩
  · intro n ctx l h _ lookup
    exact ⟨.covariantRow (lookup _ List.mem_cons_self)⟩
  · intro n ctx l h _ lookup
    exact ⟨.contravariantRow (lookup _ List.mem_cons_self)⟩
  · intro n ctx l h _ _ lookup
    exact ⟨.invariantRow (lookup _ List.mem_cons_self)
      (lookup _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  · intro p ctx a b cover _
    exact ⟨.unusedRow cover⟩

def nativeRightVar504 : Atom Nat → Option Nat
  | .tyLe _ (.var n) => some n
  | .rowLe _ (.var n) => some n
  | _ => none

def nativeBoundKeys504 (s : GeneralDeclarativeI65.State) : List Nat :=
  0 :: s.current.ordinary.normal.ordinary.filterMap nativeRightVar504

private theorem a_real_binding_bounds_its_two_names504
    {s : GeneralDeclarativeI65.State} {capture : Nat → Capture} {n : Nat}
    (b : Binding)
    (tracked : Binding.Source s capture b)
    (owner : (match b with | .value k _ _ | .row k _ _ => k) = n) :
    (capture n).lower ∈ nativeBoundKeys504 s ∧ (capture n).upper ∈ nativeBoundKeys504 s := by
  cases b with
  | value k lo hi =>
    subst n
    change ValueBind s (capture k) lo hi at tracked
    exact ⟨List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_,tracked.1,rfl⟩),
      List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_,tracked.3,rfl⟩)⟩
  | row k lo hi =>
    subst n
    change RowBind s (capture k) lo hi at tracked
    exact ⟨List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_,tracked.1,rfl⟩),
      List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_,tracked.3,rfl⟩)⟩

def boundedNativeCapture504 (s : GeneralDeclarativeI65.State) (capture : Nat → Capture)
    (n : Nat) : Capture :=
  ⟨if (capture n).lower ∈ nativeBoundKeys504 s then (capture n).lower else 0,
    0,
    if (capture n).upper ∈ nativeBoundKeys504 s then (capture n).upper else 0⟩

theorem bounded_native_capture_uses_only_original_finite_atoms504
    (s : GeneralDeclarativeI65.State) (capture : Nat → Capture) (n : Nat) :
    (boundedNativeCapture504 s capture n).lower ∈ nativeBoundKeys504 s ∧
    (boundedNativeCapture504 s capture n).upper ∈ nativeBoundKeys504 s ∧
    (boundedNativeCapture504 s capture n).center = 0 := by
  have z : 0 ∈ nativeBoundKeys504 s := List.mem_cons_self
  constructor
  · unfold boundedNativeCapture504
    split <;> assumption
  · constructor
    · change (if (capture n).upper ∈ nativeBoundKeys504 s then (capture n).upper else 0) ∈ nativeBoundKeys504 s
      split <;> assumption
    · rfl

/-- Only real right-variable atoms are needed to bound capture endpoints.
The center is not a head binding input. This does not construct an
assignment for a candidate's body or constrain old model fits. -/
theorem every_actual_native_read_has_the_same_read_with_finitely_supported_endpoints504
    {s : GeneralDeclarativeI65.State} {capture : Nat → Capture}
    {ctx : Bool} {p : Pattern} {lo hi : Endpoint Nat} {found : List Binding}
    (d : DeepRead s capture ctx p lo hi found) :
    Nonempty (DeepRead s (boundedNativeCapture504 s capture) ctx p lo hi found) := by
  apply original_native_read_can_change_capture_when_all_its_same_bindings_are_preserved504 d
  intro b seen
  have given := GeneralDeclarativeI65.deep_reads_retain_all_sources d b seen
  cases b with
  | value k l h =>
    have keys := a_real_binding_bounds_its_two_names504 (.value k l h) given rfl
    obtain ⟨a,b,c,d⟩ := given
    exact ⟨by simpa [boundedNativeCapture504,keys.1] using a,
      by simpa [boundedNativeCapture504,keys.1] using b,
      by simpa [boundedNativeCapture504,keys.2] using c,
      by simpa [boundedNativeCapture504,keys.2] using d⟩
  | row k l h =>
    have keys := a_real_binding_bounds_its_two_names504 (.row k l h) given rfl
    obtain ⟨a,b,c,d⟩ := given
    exact ⟨by simpa [boundedNativeCapture504,keys.1] using a,
      by simpa [boundedNativeCapture504,keys.1] using b,
      by simpa [boundedNativeCapture504,keys.2] using c,
      by simpa [boundedNativeCapture504,keys.2] using d⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
