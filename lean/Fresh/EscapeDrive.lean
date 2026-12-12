import Fresh.EscapeCall

/-! One interaction can finish multiple nested applications. No
    recursion limit is needed for the outer loop: the pending stages
    strictly decrease at every internal transfer. -/
namespace Fresh.Effect.Branch.Escape
open Machine
variable {n : Nat}

def Program.stages : Program n → Nat
  | .eval _ => 1
  | .apply _ p => p.stages + 2

inductive Mode (n : Nat) where
  | make (f : Image n) (arg : Program n)
  | work

structure Context (n : Nat) where
  mode : Mode n
  stack : List (Closure n)

def Context.count (c : Context n) := c.stack.length +
  match c.mode with
  | .make _ arg => arg.stages + 2
  | .work => 1

abbrev State (n : Nat) := Context n × Seg.Config n

def enter (stack : List (Closure n)) : Program n → State n
  | .eval code => (⟨.work,stack⟩,Seg.start code)
  | .apply f arg => (⟨.make f arg,stack⟩,Seg.start f.action)

theorem enter_count (stack : List (Closure n)) (p) :
    (enter stack p).1.count = stack.length + p.stages := by
  cases p <;> rfl

inductive Answer (n : Nat) where
  | done (v : Option Value)
  | ask (o : Mark n) (x : Nat) (c : Context n) (r : Seg.Segment n)

inductive Step (n : Nat) where
  | exit (a : Answer n)
  | jump (next : State n)

def sendBack (stack : List (Closure n)) (v : Option Value) : Step n :=
  match v, stack with
  | some x,c::tail => .jump (⟨.work,tail⟩,c.enter x)
  | _, _ => .exit (.done v)

def created (m : Image n) (p : Program n) (stack : List (Closure n)) : Event n → Step n
  | .stuck => .exit (.done none)
  | .ready c => .jump (enter (c::stack) p)
  | .request o x r => .exit (.ask o x ⟨.make m p,stack⟩ r)

def dispatch : Context n → Seg.Control n → Step n
  | ⟨.make m p,stack⟩, u => created m p stack (m.dispatch u)
  | ⟨.work,stack⟩, .ret v => sendBack stack v
  | ⟨.work,stack⟩, .ask o x r => .exit (.ask o x ⟨.work,stack⟩ r)
  | _, _ => .exit (.done none)

theorem decreases {ctx : Context n} {u next} (hit : dispatch ctx u = .jump next) :
    ctx.count = next.1.count + 1 := by
  obtain ⟨mode,stack⟩ := ctx
  cases mode with
  | make m p =>
    rw [dispatch] at hit
    generalize m.dispatch u = e at hit
    cases e <;> simp only [created] at hit <;> cases hit
    rw [enter_count]
    simp only [Context.count,List.length_cons]
    omega
  | work =>
    cases u <;> simp only [dispatch] at hit <;> try contradiction
    simp only [sendBack] at hit
    split at hit <;> cases hit
    simp [Context.count]

def step (d : Nat) (q : State n) := (Seg.run d q.2).map (dispatch q.1)

def drive (d : Nat) : Nat → State n → Option (Answer n)
  | 0, _ => none
  | l+1, q => do
    match ← step d q with
    | .exit a => some a
    | .jump r => drive d l r

def observe (d : Nat) (q : State n) := drive d q.1.count q

def continueWith (d : Nat) : Step n → Option (Answer n)
  | .exit a => some a
  | .jump r => observe d r

theorem advance {q : State n} {d e} (hit : step d q = some e) :
    observe d q = continueWith d e := by
  obtain ⟨u,_,eq⟩ := Option.map_eq_some_iff.mp hit
  cases e with
  | exit a =>
    have pos : 0 < q.1.count := by
      unfold Context.count
      cases q.1.mode <;> simp only <;> omega
    unfold observe
    cases k : q.1.count with
    | zero => exact False.elim ((Nat.ne_of_gt pos) k)
    | succ => rw [drive,hit]; rfl
  | jump r =>
    unfold observe
    rw [decreases eq,drive,hit]
    rfl

theorem stable {q : State n} {d e i} (hit : step d q = some e) (le : d ≤ i) :
    step i q = some e := by
  obtain ⟨c,h,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [step,Logic.run_more h le]; rfl

end Fresh.Effect.Branch.Escape
