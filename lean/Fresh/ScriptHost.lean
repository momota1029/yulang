import Fresh.ScriptReentry
import Fresh.EffectResidual

/-! §§5.2–5.5. The standard out::write is an ordinary operation up to
    the terminal boundary. Payload numbers stand for immutable strings.
    Zero encodes the unique unit reply. -/
namespace Fresh.ScriptHost
open Effect
variable {n : Nat} {α β : Type} (out : Key)

/-- At the outermost boundary there are no more user handlers.
    The nominal identity still matters even if the spelling is shared. -/
def close (q : Row n) : Row n := fun o => q o ∧ o.key ≠ out

def observe : Trace n α → List Nat → Trace n (List Nat × α)
  | .ret x, acc => .ret (acc.reverse, x)
  | .ask o v k, acc =>
    if o.key = out then observe (k 0) (v::acc)
    else .ask o v fun x => observe (k x) acc

theorem terminal {q : Row n} {p : α → Prop} (t : Trace n α)
    (h : t.Fits q p) (acc : List Nat) :
    (observe out t acc).Fits (close out q) (fun a => p a.2) := by
  induction t generalizing acc with
  | ret x => exact h
  | ask o v k ih =>
    rw [observe]
    split
    · exact ih 0 (h.2 0) _
    · exact ⟨⟨h.1,by assumption⟩,fun i => ih i (h.2 i) _⟩

/-- A shallow arm gets a bare continuation. A miss keeps the handler
    around every possible reply to the forwarded operation. -/
def listen (target : Mark n) (test : Nat → Bool) (value : α → Trace n β)
    (arm : Nat → (Nat → Trace n α) → Trace n β) :
    Trace n α → List Nat → Trace n (List Nat × β)
  | .ret a, acc => observe out (value a) acc
  | .ask o v k, acc =>
    if o = target ∧ test v then observe out (arm v k) acc
    else if o.key = out then listen target test value arm (k 0) (v::acc)
    else .ask o v fun x => listen target test value arm (k x) acc

theorem dispatch (target : Mark n) (test : Nat → Bool) (value : α → Trace n β)
    (arm : Nat → (Nat → Trace n α) → Trace n β) (t : Trace n α) (acc : List Nat) :
    listen out target test value arm t acc =
    observe out (t.handle target test value arm) acc := by
  induction t generalizing acc with
  | ret => rfl
  | ask o v k ih =>
    rw [listen,Trace.handle]
    split
    · rfl
    · rw [observe]
      split
      · exact ih 0 _
      · exact congrArg (Trace.ask o v) (funext fun x => ih x _)

/-- A checked operation arm may resume more than once. Only the
    input is narrowed by coverage. Every write of the arm itself
    must fit the inferred row before terminal interpretation. -/
theorem checked {input values arms : Row n} {P : α → Prop} {Q : β → Prop}
    (target : Mark n) (pat : Pattern) (value : α → Trace n β)
    (arm : Nat → (Nat → Trace n α) → Trace n β)
    (v : ∀ a, P a → (value a).Fits values Q)
    (op : ∀ x k, pat.matchesPayload x = true → (∀ y, (k y).Fits input P) →
      (arm x k).Fits arms Q)
    (t : Trace n α) (h : t.Fits input P) (acc : List Nat) :
    (listen out target pat.matchesPayload value arm t acc).Fits
      (close out (join (residual input target pat) (join values arms))) (fun a => Q a.2) := by
  rw [dispatch]
  exact terminal out _ (h.handle_bound target pat value arm v op) acc

/-- Scripts with no residual operation other than the console reach
    a result and a concrete output sequence for every finite trace. -/
theorem final_output {q : Row n} {p : α → Prop} (t : Trace n α)
    (h : t.Fits q p) (ok : ∀ o, q o → o.key = out) (acc : List Nat) :
    ∃ log v, observe out t acc = .ret (log, v) ∧ p v := by
  have bound := terminal out t h acc
  cases eq : observe out t acc with
  | ret a =>
    rw [eq] at bound
    exact ⟨a.1, a.2, rfl, bound⟩
  | ask o _ _ =>
    rw [eq] at bound
    exact False.elim (bound.1.2 (ok o bound.1.1))

/-- In the absence of any intervening arm, emitting a known write
    immediately is valid even if its suffix has further requests. -/
theorem direct (o : Mark n) (same : o.key = out) (v : Nat)
    (k : Nat → Trace n α) (acc : List Nat) :
    observe out (.ask o v k) acc = observe out (k 0) (v::acc) := by
  rw [observe,ite_eq_left same]

open ScriptEscape ScriptEscape.Reentry ScriptHandlerState
/-- Compose the terminal rule with the whole execution of a
    reinstalled handler, including latent calls and arm requests. -/
theorem execution {w : Nat} {V A X Y : Type} (r : Contract n) (p : Program n w V A α X Y)
    (f : Code n α X Y) (miss) (hf : r.respects f)
    (normal : ∀ x s, (p.value x s).Fits r.output r.member)
    (arms : ∀ op v s, r.input op → p.accepts op v s = true → r.valid (p.arm op v s))
    (pass : ∀ op v s, r.input op → p.accepts op v s ≠ true → r.output op)
    (base : Nat) (cells : ScriptHandler.Cells V) (t : Trace n A)
    (ht : t.Fits r.input (fun _ => True)) (acc : List Nat) :
    let vm := observe out (execute (p.lower (linked r.table f miss)) base t cells) acc
    vm = observe out (run (p.lower (Reentry.direct f)) t (load base cells)) acc ∧
      vm.Fits (close out r.output) (fun a => r.member a.2) := by
  have h := Reentry.execution r p f miss hf normal arms pass base cells t ht
  dsimp only
  rw [← h.1]
  exact ⟨rfl,terminal out _ h.2 acc⟩

end Fresh.ScriptHost
