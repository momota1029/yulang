import Yulang.NestedColumns

/-!
§7.6. A recursive value can be known only when the program runs. Pass
the text and its exposed-space bit back together. Depth counts live
constructor calls, so siblings have the same budget. Names have already
been resolved for the requested mode. An atom supplies the correct
rendering of its (possibly quoted) nonrecursive argument.
-/
namespace Yulang.RecursiveRendering

abbrev Shown := String × Bool

inductive Tree where
  | atom (shown : Shown)
  | node (name : String) (args : List Tree)

def assemble (name : String) (args : List Shown) : Shown :=
  if args.isEmpty then (name, false)
  else if args.any Prod.snd then
    (name ++ "(" ++ String.intercalate ", " (args.map Prod.fst) ++ ")", false)
  else (name ++ " " ++ String.intercalate " " (args.map Prod.fst), true)

theorem unary (name : String) (x : Shown) :
    assemble name [x] = NestedColumns.showUnary name x := by
  rcases x with ⟨s, _ | _⟩ <;> rfl

def render : Tree → Shown
  | .atom x => x
  | .node name args => assemble name (args.map render)

def bound (ds : List Nat) : Nat := ds.foldr max 0

def height : Tree → Nat
  | .atom _ => 0
  | .node _ args => bound (args.map height) + 1

def run : Nat → Tree → Option Shown
  | _, .atom x => some x
  | 0, .node .. => none
  | d + 1, .node name args => (args.mapM (run d)).map (assemble name)

private theorem children (d : Nat) (ih : ∀ t, run d t =
    if height t ≤ d then some (render t) else none) (args : List Tree) :
    args.mapM (run d) =
      if bound (args.map height) ≤ d then some (args.map render) else none := by
  induction args with
  | nil => simp [bound]
  | cons h ts prev =>
    rw [List.mapM_cons, ih, prev]
    have step : bound ((h :: ts).map height) = max (height h) (bound (ts.map height)) := rfl
    rw [step]
    by_cases a : height h ≤ d <;> by_cases b : bound (ts.map height) ≤ d <;>
      simp [a, b, Nat.max_le]

theorem run_eq (d : Nat) (t : Tree) :
    run d t = if height t ≤ d then some (render t) else none := by
  induction d generalizing t with
  | zero => cases t <;> simp [run, height, render]
  | succ d ih =>
    cases t with
    | atom x => simp [run, height, render]
    | node name args =>
      rw [run, children d ih, height, render]
      simp only [Nat.succ_le_succ_iff]
      split <;> rfl

theorem run_iff (d : Nat) (t : Tree) (out : Shown) :
    run d t = some out ↔ height t ≤ d ∧ render t = out := by
  rw [run_eq]
  by_cases h : height t ≤ d <;> simp [h]

theorem enough (t : Tree) : run (height t) t = some (render t) := by
  simp [run_eq]

theorem exposed_iff (name : String) (args : List Tree) :
    (render (.node name args)).2 = true ↔
      args ≠ [] ∧ ∀ t ∈ args, (render t).2 = false := by
  simp only [render, assemble]
  split <;> simp_all only [List.isEmpty_iff, List.map_eq_nil_iff]
  · simp_all
  split <;> simp_all [List.any_eq_true]

end Yulang.RecursiveRendering
