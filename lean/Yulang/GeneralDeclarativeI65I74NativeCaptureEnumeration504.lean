import Yulang.GeneralDeclarativeI65I74NativeCaptureFiniteSupport504

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Binding)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern)
open CommonRecursiveNominalIntervals (Endpoint)
open G06Scope498

def nativeBindingName504 : Binding → Nat
  | .value n _ _ | .row n _ _ => n

mutual
def nativePatternBinders504 : Pattern → List Nat
  | .var n => [n]
  | .app _ ps => nativePatternListBinders504 ps
  | _ => []

def nativePatternListBinders504 : List Pattern → List Nat
  | [] => []
  | p::ps => nativePatternBinders504 p ++ nativePatternListBinders504 ps
end

theorem every_native_leaf_binder_occurs_in_the_actual_pattern504
    {s : GeneralDeclarativeI65.State} {capture : Nat → Capture}
    {ctx : Bool} {p : Pattern} {lo hi : Endpoint Nat} {found : List Binding}
    (d : DeepRead s capture ctx p lo hi found) :
    ∀ b ∈ found, nativeBindingName504 b ∈ nativePatternBinders504 p := by
  refine @DeepRead.rec s capture
    (fun _ p _ _ found _ => ∀ b ∈ found, nativeBindingName504 b ∈ nativePatternBinders504 p)
    (fun _ _ ps _ _ found _ => ∀ b ∈ found, nativeBindingName504 b ∈ nativePatternListBinders504 ps)
    (fun _ _ p _ _ found _ => ∀ b ∈ found, nativeBindingName504 b ∈ nativePatternBinders504 p)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ctx p lo hi found d
  · intro n l h ctx proof b hit
    cases List.mem_singleton.mp hit
    exact List.mem_cons_self
  · intro ctx ls hs found key ps params use hNames hModes read ih
    exact ih
  · intro _ _ impossible; cases impossible
  · intro ctx param pat a b current params ps ls hs later head tail ihHead ihTail item occurs
    rcases List.mem_append.mp occurs with left|right
    · exact List.mem_append_left _ (ihHead item left)
    · exact List.mem_append_right _ (ihTail item right)
  · intro ctx p lo hi found read ih
    exact ih
  · intro ctx p lo hi found read ih
    exact ih
  · intro ctx p lf rt a b one two ihOne ihTwo item occurs
    exact (List.mem_append.mp occurs).elim (ihOne item) (ihTwo item)
  · intro p ctx lo hi _ _ impossible; cases impossible
  · intro n ctx lo hi _ b occurs
    cases List.mem_singleton.mp occurs
    exact List.mem_cons_self
  · intro n ctx lo hi _ b occurs
    cases List.mem_singleton.mp occurs
    exact List.mem_cons_self
  · intro n ctx a b _ _ item occurs
    rcases List.mem_cons.mp occurs with left|right
    · cases left; exact List.mem_cons_self
    · cases List.mem_singleton.mp right; exact List.mem_cons_self
  · intro p ctx lo hi _ _ impossible; cases impossible

def nativeCaptureOptions504 (s : GeneralDeclarativeI65.State) : List Capture :=
  (nativeBoundKeys504 s).flatMap fun lo =>
    (nativeBoundKeys504 s).map fun hi => (⟨lo,0,hi⟩ : Capture)

def nativeCaptureTables504 (options : List Capture) : List Nat → List (List (Nat × Capture))
  | [] => [[]]
  | n::names => options.flatMap fun c =>
      (nativeCaptureTables504 options names).map fun tail => (n,c)::tail

def captureFromNativeTable504 : List (Nat × Capture) → Nat → Capture
  | [],_ => ⟨0,0,0⟩
  | (key,cap)::tail,n => if key = n then cap else captureFromNativeTable504 tail n

private theorem map_bounded_choices_is_in_the_native_table_list504
    (options : List Capture) (capture : Nat → Capture) (names : List Nat)
    (each : ∀ n ∈ names, capture n ∈ options) :
    names.map (fun n => (n,capture n)) ∈ nativeCaptureTables504 options names := by
  induction names with
  | nil => exact List.mem_cons_self
  | cons n names ih =>
    apply List.mem_flatMap.mpr
    exact ⟨capture n,each n List.mem_cons_self,List.mem_map.mpr
      ⟨_,ih (fun j hj => each j (List.mem_cons_of_mem _ hj)),rfl⟩⟩

private theorem mapped_native_table_agrees_at_every_listed_binder504
    (capture : Nat → Capture) (names : List Nat) {n : Nat}
    (present : n ∈ names) :
    captureFromNativeTable504 (names.map fun j => (j,capture j)) n = capture n := by
  induction names with
  | nil => cases present
  | cons a rest ih =>
    by_cases h : a = n
    · subst a; simp [captureFromNativeTable504]
    · simp [captureFromNativeTable504,h,ih ((List.mem_cons.mp present).resolve_left (fun eq => h eq.symm))]

/-- An exact native read can be reproduced from a finite table of original
binder names and original atom positions, with one shared entry per lookup.
This is an existence result under the original source state, not a
binder-resolution or language-finalization policy. -/
theorem native_read_existence_reduces_to_a_finite_capture_table504
    {s : GeneralDeclarativeI65.State} {ctx : Bool} {p : Pattern}
    {lo hi : Endpoint Nat} {found : List Binding} :
    (∃ capture : Nat → Capture, Nonempty (DeepRead s capture ctx p lo hi found)) ↔
    ∃ table : List (Nat × Capture), table ∈ nativeCaptureTables504 (nativeCaptureOptions504 s) (nativePatternBinders504 p) ∧
      Nonempty (DeepRead s (captureFromNativeTable504 table) ctx p lo hi found) := by
  constructor
  · rintro ⟨cap,⟨d⟩⟩
    let bounded := boundedNativeCapture504 s cap
    let ns := nativePatternBinders504 p
    let table := ns.map fun n => (n,bounded n)
    obtain ⟨read⟩ := every_actual_native_read_has_the_same_read_with_finitely_supported_endpoints504 d
    have hcap (n : Nat) : bounded n ∈ nativeCaptureOptions504 s := by
      obtain ⟨lo,hi,center⟩ := bounded_native_capture_uses_only_original_finite_atoms504 s cap n
      apply List.mem_flatMap.mpr
      refine ⟨(bounded n).lower,lo,List.mem_map.mpr ⟨(bounded n).upper,hi,?_⟩⟩
      cases h : bounded n with
      | mk l c u =>
        change (bounded n).center = 0 at center
        rw [h] at center
        cases center
        rfl
    refine ⟨table,map_bounded_choices_is_in_the_native_table_list504 _ bounded ns (fun n _ => hcap n),?_⟩
    apply original_native_read_can_change_capture_when_all_its_same_bindings_are_preserved504 read
    intro b seen
    have actual := GeneralDeclarativeI65.deep_reads_retain_all_sources read b seen
    have binder := every_native_leaf_binder_occurs_in_the_actual_pattern504 read b seen
    have same := mapped_native_table_agrees_at_every_listed_binder504 bounded ns binder
    cases b with
    | value k l h =>
      change captureFromNativeTable504 table k = bounded k at same
      change GeneralDeclarativeI65.ValueBind s (captureFromNativeTable504 table k) l h
      rw [same]
      exact actual
    | row k l h =>
      change captureFromNativeTable504 table k = bounded k at same
      change GeneralDeclarativeI65.RowBind s (captureFromNativeTable504 table k) l h
      rw [same]
      exact actual
  · rintro ⟨table,_,yes⟩
    exact ⟨captureFromNativeTable504 table,yes⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
