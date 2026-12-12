import Fresh.NominalSafety

/-! Fuse the constructor and its elimination. The key determines a
    fixed destination at compile time. Preserve the evaluation of
    ignored payloads, including their forwarded requests. -/
namespace Fresh.Effect.Branch.Nominal
open Machine
variable {n : Nat}

inductive Target (n : Nat) where
  | miss
  | ignore (x : Instr n)
  | read (x : Instr n)
  | call (x : Instr n)

inductive Program (n : Nat) where
  | null (dest : Target n)
  | data (x : Instr n) (dest : Target n)
  | fn (m : Escape.Image n) (dest : Target n)
  | branch (test : Instr n) (yes no : Program n)

def target (rs : Rows n) (k : Key) : Target n :=
  match select rs k with
  | none => .miss
  | some a => match a.body with
    | .ignore x => .ignore (emit x)
    | .read x => .read (emit x)
    | .call x => .call (emit x)

def lower (rs : Rows n) : Subject n → Program n
  | .null k => .null (target rs k)
  | .data k x => .data (emit x) (target rs k)
  | .fn k f => .fn f.emit (target rs k)
  | .branch x a b => .branch (emit x) (lower rs a) (lower rs b)

def Source.compile (x : Source n) := x.infer.map fun s => (s,lower x.rows x.subject)

theorem complete (x : Source n) (s) : (∃ p, x.compile = some (s,p)) ↔ x.Typing s := by
  rw [← exact]
  cases h : x.infer <;> simp [Source.compile,h]

inductive Mode (n : Nat) where
  | test (yes no : Program n)
  | data (dest : Target n)
  | make (m : Escape.Image n) (dest : Target n)
  | arg (c : Escape.Closure n)
  | finish

inductive Step (n : Nat) where
  | done (v : Option Value)
  | ask (o : Mark n) (x : Nat) (m : Mode n) (r : Seg.Segment n)
  | work (m : Mode n) (q : Seg.Config n)

def start : Program n → Step n
  | .null (.ignore x) => .work .finish (Seg.start x)
  | .null _ => .done none
  | .data x d => .work (.data d) (Seg.start x)
  | .fn m d => .work (.make m d) (Seg.start m.action)
  | .branch x a b => .work (.test a b) (Seg.start x)

def finish : Mode n → Option Value → Step n
  | .test a b,some (.bit t) => start (if t then a else b)
  | .data (.ignore x),some _ => .work .finish (Seg.start x)
  | .data (.read x),some v => .work .finish ((Escape.Closure.mk x {}).enter v)
  | .arg c,some v => .work .finish (c.enter v)
  | .finish,v => .done v
  | _,_ => .done none

def created (m : Escape.Image n) (d : Target n) : Escape.Event n → Step n
  | .stuck => .done none
  | .request o x r => .ask o x (.make m d) r
  | .ready c => match d with
    | .ignore x => .work .finish (Seg.start x)
    | .call x => .work (.arg c) (Seg.start x)
    | _ => .done none

def advance (m : Mode n) (u : Seg.Control n) : Step n :=
  match m with
  | .make p d => created p d (p.dispatch u)
  | _ => match u with
    | .ret v => finish m v
    | .ask o x r => .ask o x m r
    | _ => .done none

def resume (m : Mode n) (r : Seg.Segment n) (i : Nat) := Step.work m (Seg.resume {} r i)

inductive Runs : Step n → Run n → Prop where
  | done {v} : Runs (.done v) (.ret v)
  | ask {o x m r k} : (∀ i, Runs (resume m r i) (k i)) → Runs (.ask o x m r) (.ask o x k)
  | work {m q u b t} : Seg.run b q = some u → Runs (advance m u) t → Runs (.work m q) t

end Fresh.Effect.Branch.Nominal
