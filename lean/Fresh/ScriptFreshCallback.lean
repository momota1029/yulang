import Fresh.ScriptCallbackState
import Fresh.ScriptCall

/-! §5.2–5.5. A reinstallation can pass a fresh closure which calls
    the previous callback and continues with the captured state.
    Newest closure first, innermost return first. -/
namespace Fresh.Effect.ScriptRows.FreshCallback
open StateRows ScriptHandlerState
variable {n : Nat} {V A : Type}

abbrev Post (n : Nat) (A : Type) := A → Trace n A

def source (seed : Trace n A) : List (Post n A) → Trace n A
  | [] => seed
  | f :: fs => (source seed fs).bind f

def unwind (t : Trace n A) : List (Post n A) → Trace n A
  | [] => t
  | f :: fs => unwind (t.bind f) fs

def enter (seed : Trace n A) : List (Post n A) → List (Post n A) → Trace n A
  | [], stack => unwind seed stack
  | f :: fs, stack => enter seed fs (f :: stack)

/-- Equality of traces includes every possible reply to requests in
    the seed and in the work pending on each return. -/
theorem execute (seed : Trace n A) (history stack : List (Post n A)) :
    enter seed history stack = unwind (source seed history) stack := by
  induction history generalizing stack with
  | nil => rfl
  | cons f fs ih => rw [enter, ih, unwind, source]

def Covers (initial added out : Row n) :=
  ∀ (seed : Trace n Nat) (fs : List (Post n Nat)), safe initial seed →
    (∀ f ∈ fs, ∀ x, safe added (f x)) → safe out (enter seed fs [])

/-- Both contributions are necessary over arbitrary finite histories.
    No provenance or permission is erased by the return frames. -/
theorem principal (initial added out : Row n) :
    Covers initial added out ↔ ∀ o, join initial added o → out o := by
  constructor
  · intro all o h
    rcases h with h | h
    · exact (all (.ask o 0 .ret) [] ⟨h,fun _ => trivial⟩ (by simp)).1
    · have t := all (.ret 0) [fun _ => .ask o 0 .ret] trivial
        (by intro f mem x; obtain rfl := List.mem_singleton.mp mem; exact ⟨h,fun _ => trivial⟩)
      exact t.1
  · intro upper seed fs hs ok
    rw [execute,unwind]
    induction fs with
    | nil => exact hs.mono (fun o h => upper o (.inl h)) (fun _ => id)
    | cons f fs ih =>
      rw [source]
      apply sequence (ih fun g m => ok g (List.mem_cons_of_mem _ m))
      exact fun x => (ok f (by simp) x).mono (fun o h => upper o (.inr h)) (fun _ => id)

/-- Recipe and Open layouts as extracted from the script VM. -/
structure Layout where
  sources : List Nat
  parent : Nat
  start : Nat
  recursiveArgument : Nat
  destination : Nat
  limit : Nat
  deriving Repr

def Layout.check (t : Layout) :=
  decide (t.destination < t.limit ∧
    ∃ i ∈ List.range t.sources.length, t.sources[i]? = some t.parent ∧
      t.start + i = t.recursiveArgument)

def Layout.open (t : Layout) (old live : ScriptHandler.Cells V) :=
  store t.start live (t.sources.map old)

/-- Even a subsequent shot with different live registers opens the
    original parent, including when the source and target overlap. -/
theorem Layout.replay (t : Layout) (valid : t.check = true)
    (old live : ScriptHandler.Cells V) :
    t.open old live t.recursiveArgument = old t.parent := by
  obtain ⟨_,i,m,h,eq⟩ := of_decide_eq_true valid
  have lt := List.mem_range.mp m
  rw [List.getElem?_eq_getElem lt,Option.some.injEq] at h
  rw [Layout.open,← eq,field _ _ _ _ (by simpa using lt),List.getElem_map,h]

/-- The recursive Invoke clears its own register window before entry.
    Its input still denotes the parent captured by Make. -/
theorem Layout.invoke (t : Layout) (valid : t.check = true)
    (old live : ScriptHandler.Cells V) (blank : V) :
    ScriptCall.invoke (fun i => decide (t.destination ≤ i ∧ i < t.limit))
      blank (t.open old live) [(t.destination,t.recursiveArgument)] t.destination = old t.parent := by
  have h := (of_decide_eq_true valid).1
  have entry := ScriptCall.enter (fun i => decide (t.destination ≤ i ∧ i < t.limit))
    blank (t.open old live) [(t.destination,t.recursiveArgument)] (by simp) (by simp [h])
  exact (entry.1 _ _ (by simp)).trans (t.replay valid old live)

end Fresh.Effect.ScriptRows.FreshCallback
