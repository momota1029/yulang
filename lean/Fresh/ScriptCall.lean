import Fresh.ScriptFair
import Fresh.ScriptSuffix

/-! A call which still has work to do on return uses a transparent
    return frame. A handler outside that frame may take any number of
    copies of the continuation. -/
namespace Fresh.ScriptCall
open ScriptHandler ScriptTail ScriptFair

variable {α : Type}

def invoke (owns : Nat → Bool) (blank : α) (caller : Cells α) (args : List Move) :=
  writes (restore owns (fun _ => blank) caller) (stage caller args)

/-- Read every argument in the caller, even when clearing the very
    same registers. A shared register is never an argument target. -/
theorem enter (owns : Nat → Bool) (blank : α) (caller : Cells α) (args : List Move)
    (unique : (args.map Prod.fst).Nodup) (localArgs : ∀ i ∈ args.map Prod.fst, owns i = true) :
    let start := invoke owns blank caller args
    (∀ i j, (i,j) ∈ args → start i = caller j) ∧
    (∀ i, i ∉ args.map Prod.fst → owns i = true → start i = blank) ∧
    (∀ i, owns i = false → start i = caller i) := by
  have keys : (stage caller args).map Prod.fst = args.map Prod.fst := by
    simp [stage,Function.comp_def]
  refine ⟨fun i j m => install _ _ (keys.symm ▸ unique) i _
    (List.mem_map.mpr ⟨(i,j),m,rfl⟩),?_,?_⟩
  · intro i miss h
    rw [invoke,outside _ _ _ (by rw [keys]; exact miss)]
    simp [restore,h]
  · intro i h
    have miss : i ∉ args.map Prod.fst := by
      intro m
      rw [localArgs i m] at h
      contradiction
    rw [invoke,outside _ _ _ (by rw [keys]; exact miss)]
    simp [restore,h]

theorem forward (test : Accept) (fs : List Frame) (owner back : Nat) :
    ScriptHandler.search test (entry owner back false :: fs) =
      (ScriptHandler.search test fs).map (fun c => { c with inner := entry owner back false :: c.inner }) := by
  simp [ScriptHandler.search,ScriptHandler.accepts,entry]

/-- The result must be read before restoring the caller. A later
    invocation uses that same caller snapshot, and the current shared
    store. The two invocations need not produce equal results. -/
def deliver (owns : Nat → Bool) (caller final : Cells α) (src dst : Nat) :=
  restart owns caller final dst (final src)

theorem replay (owns : Nat → Bool) (caller frozen live : Cells α)
    (first again : Cells α → Cells α) (src dst : Nat) :
    let one := deliver owns caller (first (restore owns frozen live)) src dst
    let second := again (restore owns frozen one)
    let result := deliver owns caller second src dst
    result dst = second src ∧
    (∀ i, i ≠ dst → owns i = true → result i = caller i) ∧
    (∀ i, i ≠ dst → owns i = false → result i = second i) ∧
    (∀ i, owns i = true → restore owns frozen one i = frozen i) ∧
    (∀ i, owns i = false → restore owns frozen one i = one i) := by
  simp only [deliver,restart,restore]
  exact ⟨by simp,fun i miss h => by simp [miss,h],fun i miss h => by simp [miss,h],
    fun i h => by simp [h],fun i h => by simp [h]⟩

/-- Register destinations only. Save to the immutable window, clear,
    transfer arguments, restore the window, then write the result.
    Cuts, choice bookkeeping and argument evaluation are separate. -/
def targets (first size : Nat) (args : List Move) (dst : Nat) :=
  let slots := List.range' first size
  slots ++ slots ++ args.map Prod.fst ++ slots ++ [dst]

theorem writes_count (first size : Nat) (args : List Move) (dst : Nat) :
    (targets first size args dst).length = 3 * size + args.length + 1 := by
  simp [targets]
  omega

open Components ScriptSuffix

/-- The captured stack can contain a call with a wider private range
    than the handler. Protect all the caller's cells in that range.
    Returning through any number of those older frames then has no
    effect on the caller apart from the result and shared writes. -/
def unwind (saved : List ((Nat → Bool) × Cells α)) (live : Cells α) :=
  saved.foldl (fun r p => restore p.1 p.2 r) live

theorem enclosing (window : Nat → Bool) (caller live : Cells α) (dst : Nat) (answer : α)
    (saved : List ((Nat → Bool) × Cells α))
    (covers : ∀ p ∈ saved, ∀ i, p.1 i = true → window i = true) :
    restart window caller (unwind saved live) dst answer =
      restart window caller live dst answer := by
  induction saved generalizing live with
  | nil => rfl
  | cons p ps ih =>
    change restart window caller (unwind ps (restore p.1 p.2 live)) dst answer = _
    rw [ih _ (fun q m => covers q (List.mem_cons_of_mem _ m))]
    funext i
    cases h : p.1 i with
    | true => simp [restart,covers p (by simp) i h]
    | false => simp [restart,restore,h]

/-- The first list records calls and sends in this invocation only.
    A call expands to the full list of requests made by its callee.
    The graph must cover the path between consecutive local events. -/
inductive Execution (g : Graph) (sites : List Nat) : List Nat → List α → Prop
  | stop : Execution g sites [] []
  | send {i rest xs} (here : i ∈ sites) (x : α)
      (next : ∀ j js, rest = j :: js → Later g [i] j)
      (more : Execution g sites rest xs) : Execution g sites (i::rest) (x::xs)
  | call {i rest body xs ys} (here : i ∈ sites)
      (callee : Execution g sites body xs)
      (next : ∀ j js, rest = j :: js → Later g [i] j)
      (more : Execution g sites rest ys) : Execution g sites (i::rest) (xs ++ ys)

theorem once {g : Graph} {sites pcs : List Nat} {xs : List α}
    (separate : ∀ j ∈ sites, j ∉ after g sites)
    (run : Execution g sites pcs xs) : xs.length ≤ 1 := by
  have done : ∀ {i rest} {ys : List α}, i ∈ sites →
      (∀ j js, rest = j :: js → Later g [i] j) →
      Execution g sites rest ys → ys = [] := by
    intro i rest ys here next more
    have miss : ∀ j js, j ∈ sites → rest = j :: js → False := by
      intro j js mem eq
      obtain ⟨k,h,w⟩ := next j js eq
      cases List.mem_singleton.mp h
      exact separate j mem ((ScriptSuffix.exact ..).mpr ⟨_,here,w⟩)
    cases more with
    | stop => rfl
    | send m _ _ _ => exact False.elim (miss _ _ m rfl)
    | call m _ _ _ => exact False.elim (miss _ _ m rfl)
  induction run with
  | stop => simp
  | send m _ n more _ => simp [done m n more]
  | call m _ n more ih _ => simpa [done m n more] using ih

end Fresh.ScriptCall
