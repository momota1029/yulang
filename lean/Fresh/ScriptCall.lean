import Fresh.ScriptFair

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

end Fresh.ScriptCall
