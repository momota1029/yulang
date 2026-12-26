import Std

/-! A host-side property of a precomputed button table. The VM's input
contains the private state. The current screen supplies the action and
payload, so the witness for a page must retain both. No GUI operation
is added to the core calculus. -/
namespace Yulang.ScreenPublication

variable {X State Screen Button : Type} {size : Nat}

/-- Include the first screen and every subsequent screen. The bit
distinguishes a complete run from rejection of the next button. -/
def trace (step : X → Button → Option X) (view : X → Screen) (x : X) :
    List Button → List Screen × Bool
  | [] => ([view x], true)
  | b :: bs =>
    match step x b with
    | none => ([view x], false)
    | some y =>
      let tail := trace step view y bs
      (view x :: tail.1, tail.2)

/-- If all page edges agree with one live click (including absent
buttons), the published screens agree for any finite sequence, even
when it revisits a page. This assumes the edge check. It does not
verify the Rust enumerator, VM, HTML encoding or DOM. -/
theorem replay (step : State × Screen → Button → Option (State × Screen))
    (frame : Fin size → State × Screen) (next : Fin size → Button → Option (Fin size))
    (edge : ∀ p b, (next p b).map frame = step (frame p) b)
    (p : Fin size) (buttons : List Button) :
    trace next (fun i => (frame i).2) p buttons =
      trace step Prod.snd (frame p) buttons := by
  induction buttons generalizing p with
  | nil => rfl
  | cons b bs ih =>
    cases h : next p b with
    | none => simp [trace, ← edge, h]
    | some q => simp [trace, ← edge, h, ih q]

/-! A free-input app resumes a checked instance. Index the persistent blocks
*after* growing a fresh memory to the saved page count, so a new block
originally contains zeroes. The model assumes identical non-memory state,
faithful encoding of the blocks and an unwound scratch stack with no live
data. It does not model Wasm instructions or compression. -/
namespace Memory

variable {Block : Type} [DecidableEq Block]

def changes (initial ready : Fin size → Block) :
    List (Fin size) → List (Fin size × Block)
  | [] => []
  | i :: rest =>
    if initial i = ready i then changes initial ready rest
    else (i, ready i) :: changes initial ready rest

def read (initial : Fin size → Block) (index : Fin size) :
    List (Fin size × Block) → Block
  | [] => initial index
  | (i, value) :: rest => if i = index then value else read initial index rest

theorem read_changes (initial ready : Fin size → Block) (index : Fin size)
    (indices : List (Fin size)) :
    read initial index (changes initial ready indices) =
      if index ∈ indices then ready index else initial index := by
  induction indices with
  | nil => simp [read, changes]
  | cons i rest ih =>
    by_cases same : i = index
    · subst i
      by_cases equal : initial index = ready index <;> simp [changes, read, ih, equal]
    · simp only [changes]
      split <;> simp [read, ih, same, Ne.symm same]

theorem resume (initial ready : Fin size → Block)
    (step : (Fin size → Block) → Button → Option (Fin size → Block))
    (screen : (Fin size → Block) → Screen) (events : List Button) :
    trace step screen (fun i => read initial i (changes initial ready (List.finRange size))) events =
      trace step screen ready events := by
  have restored : (fun i => read initial i (changes initial ready (List.finRange size))) = ready := by
    funext i
    simp [read_changes]
  rw [restored]

end Memory
end Yulang.ScreenPublication
