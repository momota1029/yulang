import Fresh.UnionReturnStartup

/-! A script observes each successful initializer, including its actual tag,
    at the point of publication. Later failure keeps the completed prefix. -/
namespace Fresh.Interval.UnionFlow.Returns.Cells
open Heads (Source)
open Capture (addr Stored)
open Specialize (key)

abbrev Trace := List (Nat × Datum) × Result

def trace (run : Heap → Exec) (root : Nat) (v : Value) (h : Heap) : List Nat → Trace
  | [] => ([], run h root v)
  | j::js => match run h j (.bit false) with
    | .ok x =>
      let rest := trace run root v (h.write (addr j) x) js
      ((j,x)::rest.1,rest.2)
    | failure => ([],failure)

theorem erase_trace (run root v h js) :
    (trace run root v h js).2 = startup run root v h js := by
  induction js generalizing h with
  | nil => rfl
  | cons j js ih =>
    rw [trace,startup]
    cases run h j (.bit false) <;> first | rfl | exact ih _

theorem trace_prefix (run root v h js) :
    (trace run root v h js).1.map Prod.fst <+: js := by
  induction js generalizing h with
  | nil => exact ⟨[],rfl⟩
  | cons j js ih =>
    rw [trace]
    cases run h j (.bit false) with
    | ok x =>
      obtain ⟨suffix,eq⟩ := ih (h.write (addr j) x)
      exact ⟨suffix,congrArg (j :: ·) eq⟩
    | _ => exact ⟨_,rfl⟩

variable {p : Source} {s : Heads.Env} {b : Bank} {h : Heap} {i : Nat}
variable {jobs pending : List Nat}

private theorem preserve (heads : p.Rules s) (ok : analyze (p.lower s) = some b)
    (legal : Legal (p.lower s) jobs)
    (valid : Valid p.catalog (load (build (p.lower s) b)) h) (stored : Stored jobs pending h)
    (order : Capture.Ordered (p.lower s) pending) (has : Present (load (build (p.lower s) b)) pending)
    {e} (v : Value) (hit : (load (build (p.lower s) b)).read (key i v.kind) = some e)
    (k : Kept jobs i v.kind) (n) :
    trace (loaded (load (emitImage (p.lower s) jobs b)) n) i v h pending =
      trace (original p jobs n) i v h pending := by
  induction pending generalizing h with
  | nil =>
    rw [trace,trace]
    unfold loaded
    rw [pruned legal b h n i v k]
    exact congrArg (Prod.mk _) (simulate heads ok valid stored (by simp [Capture.Ready]) v hit n).1
  | cons j js ih =>
    obtain ⟨_,ready,rest⟩ := order
    obtain ⟨u,found⟩ := has j (.head _)
    have same : Agrees p.catalog u (original p jobs n h j (.bit false))
        (loaded (load (build (p.lower s) b)) n h j (.bit false)) :=
      simulate heads ok valid stored ready (.bit false) found n
    have eq : loaded (load (emitImage (p.lower s) jobs b)) n h j (.bit false) =
        original p jobs n h j (.bit false) :=
      (pruned legal b h n j (.bit false) (.inr rfl)).trans same.1
    rw [trace,trace,eq]
    have safe := same.1 ▸ same.2
    cases step : original p jobs n h j (.bit false) with
    | ok x =>
      rw [step] at safe
      simp only [ih (valid.write found safe) (stored.write x) rest (fun l mem => has l (.tail _ mem))]
    | _ => rfl

/-- The same image gives every consumer of the ordered event stream
    exactly the source events, including on timeout and fatal abort. -/
theorem script {file} (built : compile p jobs = some file) {e} (v : Value)
    (hit : (load file).read (key i v.kind) = some e) (n) :
    trace (loaded (load file) n) i v .empty jobs =
      trace (original p jobs n) i v .empty jobs := by
  obtain ⟨s,least,⟨_,order,legal⟩,b,ok,rfl,has⟩ := (compiled ..).mp built
  rw [lookup] at hit
  split at hit
  next k =>
    refine preserve least.1 ok legal (by simp [Valid]) (fun j mem ne => False.elim (ne mem))
      order ?_ v hit k n
    intro j mem
    obtain ⟨u,found⟩ := has j (.tail _ mem)
    rw [addr,lookup,ite_eq_left (Or.inr rfl)] at found
    exact ⟨u,found⟩
  contradiction

end Fresh.Interval.UnionFlow.Returns.Cells
