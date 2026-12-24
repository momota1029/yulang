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

end Yulang.ScreenPublication
