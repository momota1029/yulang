import Fresh.ScriptReturn

/-! §§5.2–5.5. Call the result of a reinstated continuation in its arm.
    Earlier code handles the known tags. Other tags enter a separate
    dispatch block and return to the same continuation of the call. -/
namespace Fresh.ScriptEscape.Reentry
open Effect ScriptHandlerState ScriptHandler
variable {n w : Nat} {V A α X Y Z : Type}

structure Table where
  known : List Nat
  complete : List Nat

def Table.extra (t : Table) := t.complete.filter fun i => i ∉ t.known

/-- The new block is needed precisely at the missing sites. -/
theorem missing (t : Table) (i : Nat) :
    i ∈ t.extra ↔ i ∈ t.complete ∧ i ∉ t.known := by
  simp [Table.extra]

abbrev Code (n : Nat) (α X Y : Type) :=
  Nat → List (Field α) → X → Trace n Y

def direct (f : Code n α X Y) (c : Closure α) := f c.tag c.fields

def linked (t : Table) (f : Code n α X Y) (miss : Closure α → X → Trace n Y)
    (c : Closure α) : X → Trace n Y :=
  let tags := if c.tag ∈ t.extra then t.extra else t.known
  (Dispatch.select tags id (fun i => some (f i)) c).getD (miss c)

theorem selected (t : Table) (f : Code n α X Y) (miss) (c : Closure α)
    (h : c.tag ∈ t.complete) : linked t f miss c = direct f c := by
  have mem : c.tag ∈ if c.tag ∈ t.extra then t.extra else t.known := by
    by_cases old : c.tag ∈ t.known <;> simp [missing,old,h]
  simp [linked,Dispatch.selected,mem,direct]

/-- Finite arm code. A returned function can be applied, captured in
    a new function, or passed on after several different resumptions. -/
inductive Arm (n w : Nat) (V A α X Y : Type) where
  | finish (c : Closure α)
  | send (op : Mark n) (v : Nat) (k : Nat → Arm n w V A α X Y)
  | bare (v : Nat) (k : A → Arm n w V A α X Y)
  | again (v : Nat) (s : Args w V) (k : Closure α → Arm n w V A α X Y)
  | call (c : Closure α) (arg : X) (k : Y → Arm n w V A α X Y)

abbrev Inv (n : Nat) (α X Y : Type) := Closure α → X → Trace n Y

def eval (invoke : Inv n α X Y) (bare : Nat → Trace n A)
    (install : Nat → Args w V → Trace n (Closure α)) :
    Arm n w V A α X Y → Trace n (Closure α)
  | .finish c => .ret c
  | .send op v k => .ask op v fun x => eval invoke bare install (k x)
  | .bare v k => (bare v).bind fun x => eval invoke bare install (k x)
  | .again v s k => (install v s).bind fun c => eval invoke bare install (k c)
  | .call c x k => (invoke c x).bind fun y => eval invoke bare install (k y)

structure Contract (n : Nat) where
  table : Table
  input : Row n
  output : Row n
  latent : Row n

namespace Contract
variable (r : Contract n)

def member (c : Closure α) := c.tag ∈ r.table.complete

def valid : Arm n w V A α X Y → Prop
  | .finish c => r.member c
  | .send op _ k => r.output op ∧ ∀ x, valid (k x)
  | .bare _ k => (∀ op, r.input op → r.output op) ∧ ∀ x, valid (k x)
  | .again _ _ k => ∀ c, r.member c → valid (k c)
  | .call c _ k => r.member c ∧ (∀ op, r.latent op → r.output op) ∧ ∀ y, valid (k y)

def result (a b : Trace n (Closure α)) := a = b ∧ a.Fits r.output r.member

private theorem sequence {q : Row n} {p : Z → Prop} {t : Trace n Z}
    {a b : Z → Trace n (Closure α)} (ht : t.Fits q p)
    (inc : ∀ op, q op → r.output op) (k : ∀ x, p x → r.result (a x) (b x)) :
    r.result (t.bind a) (t.bind b) := by
  induction t with
  | ret x => exact k x ht
  | ask op v k ih =>
    have sub := fun i => ih i (ht.2 i)
    exact ⟨congrArg (Trace.ask op v) (funext fun i => (sub i).1),
      inc op ht.1,fun i => (sub i).2⟩

def respects (f : Code n α X Y) :=
  ∀ c, r.member c → ∀ x, (direct f c x).Fits r.latent (fun _ => True)

theorem arm (f : Code n α X Y) (miss) (hf : r.respects f)
    (bare : Nat → Trace n A) (source image : Nat → Args w V → Trace n (Closure α))
    (hb : ∀ v, (bare v).Fits r.input (fun _ => True))
    (ih : ∀ v s, r.result (source v s) (image v s))
    (a : Arm n w V A α X Y) (ok : r.valid a) :
    r.result (eval (direct f) bare source a) (eval (linked r.table f miss) bare image a) := by
  induction a with
  | finish c => exact ⟨rfl,ok⟩
  | send op v k sub =>
    have h := fun i => sub i (ok.2 i)
    exact ⟨congrArg (Trace.ask op v) (funext fun i => (h i).1),ok.1,fun i => (h i).2⟩
  | bare v k sub =>
    exact r.sequence (hb v) ok.1 (fun x _ => sub x (ok.2 x))
  | again v s k sub =>
    rw [eval,eval,← (ih v s).1]
    exact r.sequence (ih v s).2 (fun _ => id) (fun c hc => sub c (ok c hc))
  | call c x k sub =>
    rw [eval,eval,selected _ _ _ _ ok.1]
    exact r.sequence (hf c ok.1 x) ok.2.1 (fun y _ => sub y (ok.2.2 y))

end Contract

structure Program (n w : Nat) (V A α X Y : Type) where
  accepts : Mark n → Nat → Args w V → Bool
  value : A → Args w V → Trace n (Closure α)
  arm : Mark n → Nat → Args w V → Arm n w V A α X Y

def Program.lower (p : Program n w V A α X Y) (invoke : Inv n α X Y) :
    Handler n w V A (Closure α) where
  accepts := p.accepts
  value := p.value
  arm op v s k install := eval invoke k install (p.arm op v s)

/-- The complete request trees coincide and the inferred upper bound
    covers the linked execution, including forwarding after a miss. -/
theorem execution (r : Contract n) (p : Program n w V A α X Y)
    (f : Code n α X Y) (miss) (hf : r.respects f)
    (normal : ∀ x s, (p.value x s).Fits r.output r.member)
    (arms : ∀ op v s, r.input op → p.accepts op v s = true → r.valid (p.arm op v s))
    (pass : ∀ op v s, r.input op → p.accepts op v s ≠ true → r.output op)
    (base : Nat) (cells : Cells V) (t : Trace n A) (ht : t.Fits r.input (fun _ => True)) :
    r.result (run (p.lower (direct f)) t (load base cells))
      (execute (p.lower (linked r.table f miss)) base t cells) := by
  rw [ScriptHandlerState.compile]
  generalize load (w := w) base cells = s
  induction t generalizing s with
  | ret x => exact ⟨rfl,normal x s⟩
  | ask op v k ih =>
    rw [run,run]
    have sub := fun i a => ih i (ht.2 i) a
    by_cases hit : p.accepts op v s = true
    · simp only [Program.lower,hit,↓reduceIte]
      exact r.arm f miss hf k _ _ ht.2 sub _ (arms _ _ _ ht.1 hit)
    · simp only [Program.lower,hit]
      exact ⟨congrArg (Trace.ask op v) (funext fun i => (sub i s).1),
        pass op v s ht.1 hit, fun i => (sub i s).2⟩

end Fresh.ScriptEscape.Reentry
