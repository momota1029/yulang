import Yulang.GeneralDeclarativeI65I74NativeBindingReceipt505
import Yulang.GeneralDeclarativeI65I74BinderEndpointAlgorithms505
import Yulang.GeneralDeclarativeI65I74G06ModeWindow499

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Binding ModeWindow)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern normalize)
open CommonRecursiveNominalIntervals (Endpoint)
open G06Scope498

/-- A fixed proof question, not an enumeration or choice of origin window. -/
structure FixedNativeTask505 where
  context : Bool
  written : Pattern
  first : Endpoint Nat
  last : Endpoint Nat

/-- Native reads for several fixed tasks with one common source capture
and their exact concatenated ordered leaves. -/
inductive FixedNativeBundle505 (s : GeneralDeclarativeI65.State) (c : Nat → Capture) :
    List FixedNativeTask505 → List Binding → Type where
  | nil : FixedNativeBundle505 s c [] []
  | cons {task : FixedNativeTask505} {tail a b} :
      DeepRead s c task.context task.written task.first task.last a →
      FixedNativeBundle505 s c tail b →
      FixedNativeBundle505 s c (task::tail) (a++b)

def collectFixedNativeBundle505 (s : GeneralDeclarativeI65.State) :
    (tasks : List FixedNativeTask505) →
      Option (NativeBindingObligations505 s (fun c => FixedNativeBundle505 s c tasks))
  | [] => some (.trivial fun _ => .nil)
  | task::tail => do
    let r ← collectNativeObligations505 s (2*nativePatternMass504 task.written+2)
      task.context task.written task.first task.last
    let rest ← collectFixedNativeBundle505 s tail
    pure (r.concat rest (fun _ _ _ one suffix => .cons one suffix))

theorem fixed_native_bundle_collects_the_exact_original_leaf_order505
    {s : GeneralDeclarativeI65.State} {c : Nat → Capture}
    {tasks : List FixedNativeTask505} {leaves : List Binding}
    (d : FixedNativeBundle505 s c tasks leaves) :
    ∃ r, collectFixedNativeBundle505 s tasks = some r ∧ r.leaves = leaves := by
  induction d with
  | nil => exact ⟨_,rfl,rfl⟩
  | @cons task tail a b first rest ih =>
    obtain ⟨r,rr,ra⟩ := every_original_native_read_collects_exact_leaves505 first _ (Nat.le_refl _)
    obtain ⟨t,tt,tb⟩ := ih
    simp only [collectFixedNativeBundle505,rr,tt,Bind.bind,Option.bind]
    exact ⟨_,rfl,by change r.leaves ++ t.leaves = _; rw [ra,tb]⟩

theorem fixed_native_bundle_keeps_every_original_source_leaf505
    {s : GeneralDeclarativeI65.State} {c : Nat → Capture}
    {tasks : List FixedNativeTask505} {leaves : List Binding}
    (d : FixedNativeBundle505 s c tasks leaves) :
    ∀ b ∈ leaves, Binding.Source s c b := by
  induction d with
  | nil => intro _ bad; cases bad
  | cons first rest ih =>
    intro b used
    rcases List.mem_append.mp used with left|right
    · exact GeneralDeclarativeI65.deep_reads_retain_all_sources first b left
    · exact ih b right

def checkFixedNativeBundle505 (s : GeneralDeclarativeI65.State)
    (tasks : List FixedNativeTask505) : Bool :=
  match collectFixedNativeBundle505 s tasks with
  | none => false
  | some r => checkBinderEndpointCapture505 s r.leaves

theorem a_fixed_native_bundle_is_exactly_jointly_capturable505
    (s : GeneralDeclarativeI65.State) (tasks : List FixedNativeTask505) :
    checkFixedNativeBundle505 s tasks = true ↔
      ∃ c leaves, Nonempty (FixedNativeBundle505 s c tasks leaves) := by
  constructor
  · intro yes
    cases route : collectFixedNativeBundle505 s tasks with
    | none => simp [checkFixedNativeBundle505,route] at yes
    | some r =>
      have checked : checkBinderEndpointCapture505 s r.leaves = true := by
        simpa only [checkFixedNativeBundle505,route] using yes
      obtain ⟨c,available⟩ :=
        (binder_endpoint_search_is_exact_for_every_ordered_leaf_list505 s r.leaves).mp checked
      exact ⟨c,r.leaves,r.reify c available⟩
  · rintro ⟨c,leaves,⟨d⟩⟩
    obtain ⟨r,route,order⟩ := fixed_native_bundle_collects_the_exact_original_leaf_order505 d
    have available : ∀ b ∈ r.leaves, Binding.Source s c b := by
      rw [order]; exact fixed_native_bundle_keeps_every_original_source_leaf505 d
    simpa only [checkFixedNativeBundle505,route] using
      (binder_endpoint_search_is_exact_for_every_ordered_leaf_list505 s r.leaves).mpr ⟨c,available⟩

theorem fixed_native_bundle_iff_one_capture_reads_each_task505
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture) (tasks : List FixedNativeTask505) :
    (∃ leaves, Nonempty (FixedNativeBundle505 s c tasks leaves)) ↔
      ∀ task ∈ tasks, ∃ leaves, Nonempty (DeepRead s c task.context task.written task.first task.last leaves) := by
  induction tasks with
  | nil =>
    constructor
    · intro _ task impossible
      cases impossible
    · intro _
      exact ⟨[],⟨.nil⟩⟩
  | cons task tail ih =>
    constructor
    · rintro ⟨_,⟨d⟩⟩ t there
      cases d with
      | cons first rest =>
        rcases List.mem_cons.mp there with atHead|atTail
        · subst t; exact ⟨_,⟨first⟩⟩
        · exact ih.mp ⟨_,⟨rest⟩⟩ t atTail
    · intro all
      obtain ⟨a,⟨first⟩⟩ := all task List.mem_cons_self
      obtain ⟨b,⟨rest⟩⟩ := ih.mpr (fun t inside => all t (List.mem_cons_of_mem _ inside))
      exact ⟨a++b,⟨.cons first rest⟩⟩

/-- A typed, already selected original window, with no search performed
and no proof of capturing any leaf until the group check succeeds. -/
structure FixedAuthoredNativeTask505 (s : GeneralDeclarativeI65.State) where
  original : Capture
  written : Pattern
  window : ModeWindow s original written

def FixedAuthoredNativeTask505.toTask {s : GeneralDeclarativeI65.State}
    (r : FixedAuthoredNativeTask505 s) : FixedNativeTask505 :=
  ⟨false,normalize r.written,r.window.lower.endpoint,r.window.upper.endpoint⟩

theorem fixed_authored_windows_share_one_capture_exactly_when_the_bundle_accepts505
    (s : GeneralDeclarativeI65.State) (windows : List (FixedAuthoredNativeTask505 s)) :
    checkFixedNativeBundle505 s (windows.map FixedAuthoredNativeTask505.toTask) = true ↔
      ∃ c, ∀ request ∈ windows, ∃ leaves, Nonempty (DeepRead s c false (normalize request.written)
        request.window.lower.endpoint request.window.upper.endpoint leaves) := by
  rw [a_fixed_native_bundle_is_exactly_jointly_capturable505]
  constructor
  · rintro ⟨c,leaves,read⟩
    refine ⟨c,fun r seen => ?_⟩
    exact (fixed_native_bundle_iff_one_capture_reads_each_task505 ..).mp ⟨leaves,read⟩
      r.toTask (List.mem_map.mpr ⟨r,seen,rfl⟩)
  · rintro ⟨c,all⟩
    have one : ∀ t ∈ windows.map FixedAuthoredNativeTask505.toTask,
        ∃ leaves, Nonempty (DeepRead s c t.context t.written t.first t.last leaves) := by
      intro t seen
      obtain ⟨r,hit,rfl⟩ := List.mem_map.mp seen
      exact all r hit
    obtain ⟨leaves,read⟩ := (fixed_native_bundle_iff_one_capture_reads_each_task505 ..).mpr one
    exact ⟨c,leaves,read⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
