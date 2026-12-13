import Fresh.UnionScript

/-! Commit a successful initializer immediately. The observer can skip
    private slots, expose roots, and retain a prefix on failure. There
    is no need to buffer or replay the full initialization trace. -/
namespace Fresh.Interval.UnionFlow.Returns.Cells
open Heads (Source)
open Capture (addr)
open Specialize (key)
variable {S : Type} (emit : S → Nat → Datum → S)

def observe (run : Heap → Exec) (root : Nat) (v : Value) (h : Heap) (s : S) :
    List Nat → S × Result
  | [] => (s, run h root v)
  | j::js => match run h j (.bit false) with
    | .ok x => observe run root v (h.write (addr j) x) (emit s j x) js
    | failure => (s,failure)

def consume (s : S) (t : Trace) : S × Result :=
  (t.1.foldl (fun a (j,x) => emit a j x) s,t.2)

theorem streaming (run root v h s js) :
    observe emit run root v h s js = consume emit s (trace run root v h js) := by
  induction js generalizing h s with
  | nil => rfl
  | cons j js ih =>
    rw [observe,trace]
    cases run h j (.bit false) with
    | ok x => exact ih _ _
    | _ => rfl

/-- The callback count is at most the number of scheduled initializers.
    This excludes the evaluation and rendering costs of a single slot. -/
theorem count (run root v h js) :
    (observe (fun (n : Nat) _ _ => n+1) run root v h 0 js).1 ≤ js.length := by
  rw [streaming]
  have len := (trace_prefix run root v h js).length_le
  rw [List.length_map] at len
  have times (xs : List (Nat × Datum)) (i : Nat) :
      xs.foldl (fun n _ => n+1) i = i + xs.length := by
    induction xs generalizing i with
    | nil => rfl
    | cons _ _ ih => rw [List.foldl_cons,ih,List.length_cons]; omega
  simpa [consume,times] using len

theorem compiled_observe {p : Source} {jobs file} (built : compile p jobs = some file)
    {i e} (v : Value) (hit : (load file).read (key i v.kind) = some e) (s : S) (n) :
    observe emit (loaded (load file) n) i v .empty s jobs =
      consume emit s (trace (original p jobs n) i v .empty jobs) := by
  rw [streaming,script built v hit]

end Fresh.Interval.UnionFlow.Returns.Cells
