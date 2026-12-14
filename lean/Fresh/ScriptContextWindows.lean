import Fresh.ScriptContextSource

/-! §5.2. Repeated reinstalls retain the work after k in one window.
    Capturing another request does not visit this work. On a raw return,
    expand the frozen prefix into the fresh array exactly once. -/
namespace Fresh.Effect.ScriptRows.Context.Windows
open ScriptHandler ScriptHandlerState StateRows Branch.Machine.Seg
variable {A B : Type} {n : Nat}

def expand (pending : List A) (caller : Deck A) :=
  pending.foldl Deck.push caller

theorem expand_view (pending : List A) (caller : Deck A) :
    (expand pending caller).view = pending.reverse ++ caller.view := by
  induction pending generalizing caller with
  | nil => rfl
  | cons a rest ih =>
    change (expand rest (caller.push a)).view = _
    rw [ih,Deck.push_view,List.reverse_cons,List.append_assoc,List.singleton_append]

/-- The pending window does not intercept any request. In particular an
    older inner handler may decline and the new installation can catch. -/
theorem capture (k : Saved Frame) (caller : Deck Frame) (owner ret block : Nat)
    (test : Accept) (skip : ∀ f ∈ (saved k).reverse, ScriptHandler.accepts test f = false)
    (hit : test owner = true) :
    let arm := caller.push (entry owner ret true)
    let start := resume k arm owner block false
    ScriptHandler.search test start.view = some ⟨(saved k).reverse ++ [entry owner block false],
      entry owner ret true, caller.view⟩ ∧
    start.old.length = k.length + (arm.push (entry owner block false)).freeze.length := by
  refine ⟨?_,(windows ..).1⟩
  rw [ScriptHandler.first,ScriptHandler.stack,Deck.push_view,List.append_assoc,List.singleton_append]
  refine ⟨rfl,?_,by simp [ScriptHandler.accepts,entry,hit]⟩
  intro f h
  rcases List.mem_append.mp h with m | m
  · exact skip f m
  · rw [List.mem_singleton.mp m]
    rfl

/-- At a block's entry the answer slot holds the current raw result,
    the arm slots belong to this shot, and all other writes persist. -/
theorem resume_block (arm : Nat → Bool) (frozen live : Cells A) (raw : Nat) :
    let start := ScriptCall.deliver arm frozen live raw raw
    start raw = live raw ∧
    (∀ i, i ≠ raw → arm i = true → start i = frozen i) ∧
    (∀ i, i ≠ raw → arm i = false → start i = live i) := by
  simp only [ScriptCall.deliver,restart]
  exact ⟨by simp,fun i ne h => by simp [ne,h],fun i ne h => by simp [ne,h]⟩

def drain (pending : Frames A) := applyFrames (expand pending {}).view

theorem push (pending : Frames A) (f : A → A) :
    drain (f :: pending) = f ∘ drain pending := by
  funext x
  simp [drain,applyFrames,expand_view,Deck.empty_view,List.foldl_append]

/-- Execute a bare shot without entering a value arm. Only an explicit
    installation puts a new computation on the front of the saved list. -/
def execute (d : Decl A B) : Trace n A → Frames A → Trace n B
  | .ret x, fs => .ret (d.value (drain fs x))
  | .ask o x k, fs =>
    if decide (o = raw o.key) && d.test o.key x then
      (d.arm o.key x).eval (fun a => post (drain fs) (k a))
        (fun a f => execute d (k a) (f :: fs))
    else .ask o x fun a => execute d (k a) fs

theorem simulation (d : Decl A B) (t : Trace n A) (fs : Frames A) :
    execute d t fs = handle d t (drain fs) := by
  induction t generalizing fs with
  | ret => rfl
  | ask _ _ _ ih => simp only [execute,handle,ih,push]

def run (d : Decl A B) (r : StateRows.Report) (t : Trace n A) :=
  Collect.moveMarks release (execute d (Collect.moveMarks (admit r.mask) t) [])

theorem correspondence (d : Decl A B) (r : StateRows.Report) (t : Trace n A) :
    run d r t = interpret d r t := by
  rw [run,simulation]
  rfl

theorem sound (d : Decl A B) (r : StateRows.Report)
    (graph : r.check = true) (ok : Valid d r) (input : Row n)
    (t : Trace n A) (ht : safe input t) :
    safe (r.forced r.result input) (run d r t) := by
  rw [correspondence]
  exact Context.sound d r graph ok input t ht

theorem principal (c : Source.Report) (ok : c.check = true) (input output : Row n) :
    (∀ t, safe input t → safe output (run c.decl c.rows t)) ↔
      ∀ o, c.rows.forced c.rows.result input o → output o := by
  simp only [correspondence]
  exact c.principal ok input output

/-- The VM observer uses a back edge and a running accumulator. No
    bound on the number of visits or sequence of replies is assumed. -/
def loop (o : Key) : Nat → Nat → Trace n Nat
  | 0, acc => .ret acc
  | count+1, acc => .ask (raw o) 0 fun x => loop o count (acc+x)

theorem accumulate (o : Key) (count acc : Nat) :
    loop (n := n) o count acc =
      (Source.Report.action o count).bind fun v => .ret (acc+v) := by
  induction count generalizing acc with
  | zero => rfl
  | succ count ih =>
    simp only [loop,Source.Report.action,Trace.bind,Trace.assoc,ih,Nat.add_assoc]

theorem link (c : Source.Report) (count : Nat) :
    run (n := n) c.decl c.rows (loop (CollectorCheck.key c.target) count 0) =
      interpret c.decl c.rows (Source.Report.action (CollectorCheck.key c.target) count) := by
  simp only [correspondence,accumulate,Nat.zero_add,Trace.bind_ret]

end Fresh.Effect.ScriptRows.Context.Windows
