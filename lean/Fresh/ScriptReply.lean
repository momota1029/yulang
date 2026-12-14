import Fresh.ScriptSelected

/-! §5.2–5.5. The explicit installation in h (k e) begins before e.
    An interruption captures the pending transfer to k as well as the
    rest of e. The answer of a bare shot bypasses the value arm. -/
namespace Fresh.Effect.ScriptRows.Reply
open ScriptHandlerState StateRows
variable {A B V : Type} {w n : Nat}

def enter (h : Handler n w V A B) (k : Nat → Trace n A) :
    Trace n Nat → Args w V → Trace n B
  | .ret v, s => ScriptHandlerState.run h (k v) s
  | .ask o x j, s =>
    if h.accepts o x s then
      h.arm o x s (fun i => (j i).bind k) (fun i t => enter h k (j i) t)
    else .ask o x fun i => enter h k (j i) s

theorem install (h : Handler n w V A B) (k : Nat → Trace n A) (e : Trace n Nat)
    (s : Args w V) :
    enter h k e s = ScriptHandlerState.run h (e.bind k) s := by
  induction e generalizing s with
  | ret => rfl
  | ask o x j ih =>
    rw [enter,Trace.bind,ScriptHandlerState.run]
    simp only [ih]

/-- If evaluating the argument immediately produces a value there is
    no intermediate frame or choice boundary to keep. -/
theorem immediate (h : Handler n w V A B) (k : Nat → Trace n A) (v : Nat) (s : Args w V) :
    enter h k (.ret v) s = ScriptHandlerState.run h (k v) s := rfl

theorem move_bind (f : Mark n → Mark w) (e : Trace n Nat) (k : Nat → Trace n A) :
    Collect.moveMarks f (e.bind k) =
      (Collect.moveMarks f e).bind fun a => Collect.moveMarks f (k a) := by
  induction e with
  | ret => rfl
  | ask o x j ih => simp only [Trace.bind,Collect.moveMarks,ih]

def execute (p : Program w V A B) (r : StateRows.Report) (k : Nat → Trace n A)
    (e : Trace n Nat) (s : Args w V) :=
  Collect.moveMarks release (enter (p.handler (n+1))
    (fun a => Collect.moveMarks (admit r.mask) (k a))
    (Collect.moveMarks (admit r.mask) e) s)

theorem correspondence (p : Program w V A B) (r : StateRows.Report)
    (k : Nat → Trace n A) (e : Trace n Nat) (base : Nat) (cells : ScriptHandler.Cells V) :
    execute p r k e (load base cells) = p.execute r base cells (e.bind k) := by
  rw [execute,install,Program.execute,ScriptHandlerState.compile,move_bind]

theorem sound (p : Program w V A B) (r : StateRows.Report) (checked : r.check = true)
    (valid : p.Valid r) (k : Nat → Trace n A) (e : Trace n Nat)
    (suffix argument : Row n) (hk : ∀ a, safe suffix (k a)) (he : safe argument e)
    (base : Nat) (cells : ScriptHandler.Cells V) :
    safe (r.forced r.result (join suffix argument)) (execute p r k e (load base cells)) := by
  rw [correspondence]
  exact p.execution r checked valid _ _ _ _ (he.bind (Q := fun _ => True) (fun a _ => hk a))

open CollectorCheck

/-- Two unguarded operations. The first arm is h (k (request ())),
    and the second has arbitrary checked integer arm code. -/
structure Source where
  rows : StateRows.Report
  allowed : List Nat
  first : Pair
  request : Pair
  second : Pair
  body : StateRows.Source.Expr

namespace Source
variable (d : Source)

def lower : Selected.Decl :=
  ⟨d.allowed, [(d.first,d.body),(d.second,d.body)]⟩

def check := d.rows.check && d.lower.check d.rows &&
  decide (d.request = d.second ∧ key d.first ≠ key d.second)

/-- Justification for substituting the second arm at the first.
    The fresh request is visible. In particular, this does not
    substitute for a request protected by a caller. -/
theorem step (ok : d.check = true) (k : Nat → Trace n Nat) :
    ScriptHandlerState.run (d.lower.handler n) (.ask (raw (key d.first)) 0 k) (fun _ => 0) =
      enter (d.lower.handler n) k (.ask (raw (key d.request)) 0 .ret) (fun _ => 0) := by
  have h := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  rw [h.1,enter,ScriptHandlerState.run]
  simp [Selected.Decl.handler,Selected.Decl.body,Selected.Decl.lookup,lower,raw,origin,
    h.2,Trace.bind,immediate]

def action (count : Nat) : Trace n Nat :=
  match count with
  | 0 => .ret 0
  | k+1 => .ask (raw (key d.first)) 0 fun a => (action k).bind fun b => .ret (a+b)

abbrev Evaluator (m : Nat) := Trace m Nat → Args 1 Nat → Trace m Nat

/-- Equations of the two source arms before lowering. In the first
    equation for requests the recursive call need not decrease the tree.
    Only a raw occurrence can trigger either equation. -/
structure Equations (f : Evaluator n) : Prop where
  value : ∀ v s, f (.ret v) s = .ret v
  first : ∀ x k s, f (.ask (raw (key d.first)) x k) s =
    f ((Trace.ask (raw (key d.request)) 0 Trace.ret).bind k) s
  second : ∀ x k s, f (.ask (raw (key d.second)) x k) s =
    d.body.eval (s 0) k (fun a t => f (k a) t)
  forward : ∀ o x k s, o ≠ raw (key d.first) → o ≠ raw (key d.second) →
    f (.ask o x k) s = .ask o x fun a => f (k a) s

theorem solves (ok : d.check = true) :
    d.Equations (ScriptHandlerState.run (d.lower.handler n)) := by
  have h := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  constructor
  · intro v s
    rfl
  · intro x k s
    rw [h.1,Trace.bind,ScriptHandlerState.run,ScriptHandlerState.run]
    simp [Selected.Decl.handler,Selected.Decl.body,Selected.Decl.lookup,lower,raw,origin,
      h.2,Trace.bind]
  · intro x k s
    rw [ScriptHandlerState.run]
    simp [Selected.Decl.handler,Selected.Decl.body,Selected.Decl.lookup,lower,raw,origin,h.2]
  · intro o x k s a b
    rw [ScriptHandlerState.run,ite_eq_right]
    intro hit
    obtain ⟨clear,seen⟩ := Bool.and_eq_true_iff.mp hit
    have eq : o = raw o.key := of_decide_eq_true clear
    have no₁ : key d.first ≠ o.key := fun e => a (e.symm ▸ eq)
    have no₂ : key d.second ≠ o.key := fun e => b (e.symm ▸ eq)
    change (d.lower.lookup o.key).isSome = true at seen
    simp [Selected.Decl.lookup,lower,no₁,no₂] at seen

theorem unique (ok : d.check = true) (f : Evaluator n) :
    d.Equations f ↔ f = ScriptHandlerState.run (d.lower.handler n) := by
  refine ⟨fun laws => ?_,fun e => e.symm ▸ d.solves ok⟩
  have req := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2).1
  have g : d.Equations (ScriptHandlerState.run (d.lower.handler n)) := d.solves ok
  funext t s
  induction t generalizing s with
  | ret v => rw [laws.value,g.value]
  | ask o x k ih =>
    by_cases first : o = raw (key d.first)
    · rw [first,laws.first,g.first,req,Trace.bind,laws.second,g.second]
      simp only [Trace.bind,ih]
    by_cases second : o = raw (key d.second)
    · rw [second,laws.second,g.second]
      simp only [ih]
    rw [laws.forward o x k s first second,g.forward o x k s first second]
    simp only [ih]

theorem execution (ok : d.check = true) (input : Row n) (t : Trace n Nat) (ht : safe input t) :
    safe (d.rows.forced d.rows.result input) (d.lower.interpret t) := by
  obtain ⟨graph,decl⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  rw [← d.lower.compile d.rows decl]
  exact d.lower.program.execution _ graph (d.lower.valid _ decl) input _ _ _ ht

def complete := d.rows.emitted.isEmpty &&
  decide (key d.first ∈ d.rows.excluded.map key ∧ key d.second ∈ d.rows.excluded.map key)

/-- With both operations discharged and no new emissions, a single
    request witnesses each element of the least upper bound. -/
theorem principal (ok : d.check = true) (full : d.complete = true) (input output : Row n) :
    (∀ t, safe input t → safe output (d.lower.interpret t)) ↔
      ∀ o, d.rows.forced d.rows.result input o → output o := by
  constructor
  · intro all o h
    obtain ⟨empty,keys⟩ := Bool.and_eq_true_iff.mp full
    have both := of_decide_eq_true keys
    rw [d.rows.exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1,
      StateRows.Report.projected,List.isEmpty_iff.mp empty] at h
    rcases h with ⟨mem,left⟩ | ⟨_,bad,_⟩
    · have test := all (.ask o 0 .ret) ⟨mem,fun _ => True.intro⟩
      have pass : (d.lower.handler (n+1)).accepts
          (admit (.only d.lower.allowed) o) 0 (fun _ => 0) ≠ true := by
        intro caught
        obtain ⟨clear,hit⟩ := Bool.and_eq_true_iff.mp caught
        have eq : o = raw o.key := ((admit_raw ..).mp (of_decide_eq_true clear)).1
        have no₁ : key d.first ≠ o.key := fun e => left _ both.1 (e.symm ▸ eq)
        have no₂ : key d.second ≠ o.key := fun e => left _ both.2 (e.symm ▸ eq)
        change (d.lower.lookup o.key).isSome = true at hit
        simp [Selected.Decl.lookup,lower,no₁,no₂] at hit
      rw [Selected.Decl.interpret,Collect.moveMarks,ScriptHandlerState.run,ite_eq_right pass,
        Collect.moveMarks,release_admit] at test
      exact test.1
    · contradiction
  · intro upper t ht
    have mapSafe (u : Trace n Nat) (hu : safe (d.rows.forced d.rows.result input) u) :
        safe output u := by
      induction u with
      | ret => exact True.intro
      | ask _ _ _ ih => exact ⟨upper _ hu.1,fun a => ih a (hu.2 a)⟩
    exact mapSafe _ (d.execution ok input _ ht)

def interpret (f : Evaluator (n+1)) (t : Trace n Nat) :=
  Collect.moveMarks release (f (Collect.moveMarks (admit (.only d.allowed)) t) (fun _ => 0))

theorem source_principal (ok : d.check = true) (full : d.complete = true)
    (f : Evaluator (n+1)) (laws : d.Equations f) (input output : Row n) :
    (∀ t, safe input t → safe output (d.interpret f t)) ↔
      ∀ o, d.rows.forced d.rows.result input o → output o := by
  rw [(d.unique ok f).mp laws]
  exact d.principal ok full input output

end Source
end Fresh.Effect.ScriptRows.Reply
