import Fresh.EffectTrace

/-! A shallow handler with a single parameter and tail resumption.
    A miss forwards every response under the current handler. A matching
    arm decides explicitly whether to reinstall it and with what value.
    Zero is the erased representation of the unit argument. -/
namespace Fresh.Effect.Fold
variable {n : Nat}

inductive Source where
  | param
  | arg
  | unit
  deriving DecidableEq, Repr

inductive Arm where
  | wrap (state reply : Source)
  | resume (reply : Source)
  | finish (answer : Source)
  deriving DecidableEq, Repr

abbrev Table (n : Nat) := Mark n → Option Arm

def Source.get {α : Type} (unit state payload : α) : Source → α
  | .param => state
  | .arg => payload
  | .unit => unit

/-- The value arm is the identity. No implicit wrapping on a hit. -/
def handle (h : Table n) (s : Nat) : Trace n Nat → Trace n Nat
  | .ret x => .ret x
  | .ask o x k => match h o with
    | none => .ask o x fun y => handle h s (k y)
    | some (.finish r) => .ret (r.get 0 s x)
    | some (.resume r) => k (r.get 0 s x)
    | some (.wrap t r) => handle h (t.get 0 s x) (k (r.get 0 s x))

theorem forwarded (h : Table n) (s o x k) (outside : h o = none) :
    handle h s (.ask o x k) = .ask o x (fun y => handle h s (k y)) := by
  simp only [handle,outside]

theorem shallow (h : Table n) (s o x k r) (hit : h o = some (.resume r)) :
    handle h s (.ask o x k) = k (r.get 0 s x) := by simp only [handle,hit]

/-- `catch x: return a, _ -> a, y -> y` in the existing single-operation semantics. -/
def escape (exit : Mark n) (x : Trace n Nat) :=
  x.handle exit (fun _ => true) .ret (fun a _ => .ret a)

theorem escape_exact (o : Mark n) (s) (x : Trace n Nat) :
    handle (fun k => if k = o then some (.finish .arg) else none) s x = escape o x := by
  induction x with
  | ret => rfl
  | ask p a k ih =>
    by_cases eq : p = o <;> simp [escape] at ih <;>
      simp [handle,escape,Trace.handle,eq,ih,Source.get]

/-- Two resolved arms of a parameter-threading handler. -/
def cell (load save : Mark n) : Table n := fun o =>
  if o = load then some (.wrap .param .param)
  else if o = save then some (.wrap .arg .unit)
  else none

def send (o : Mark n) (x : Nat) : Trace n Nat := .ask o x .ret

/-- Field body `save (f (load()))`. The callback runs before the write. -/
def modify (load save : Mark n) (f : Nat → Trace n Nat) :=
  (send load 0).bind fun x => (f x).bind (send save)

/-- The continuation after the non-returning call may be arbitrary.
    In particular it cannot cause a write after a successful read. -/
theorem escape_read (load save exit : Mark n) (apart : load ≠ exit)
    (rest : Nat → Nat → Trace n Nat) :
    escape exit (modify load save (fun v => (send exit v).bind (rest v))) = send load 0 := by
  simp [escape,modify,send,Trace.bind,Trace.handle,apart]

/-- The producer invokes the callback before returning unit. Even an
    arbitrary computation following the field call and an arbitrary
    normal arm of the enclosing catch cannot affect the read. -/
theorem read_no_fallthrough (load save exit : Mark n) (apart : load ≠ exit)
    (after normal : Nat → Trace n Nat) :
    ((modify load save (send exit)).bind after).handle exit (fun _ => true) normal
      (fun a _ => .ret a) = send load 0 := by
  simp [modify,send,Trace.bind,Trace.handle,apart]

def read (load save exit : Mark n) :=
  escape exit (modify load save (fun v => send exit v))

theorem read_exact (load save exit : Mark n) (apart : load ≠ exit) :
    read load save exit = send load 0 := by
  simpa only [Trace.bind_ret,read] using escape_read load save exit apart (fun _ => .ret)

theorem read_handled (load save exit : Mark n) (apart : load ≠ exit) (s) :
    handle (cell load save) s (read load save exit) = .ret s := by
  simp [read_exact _ _ _ apart,send,handle,cell,Source.get]

theorem read_then (load save exit : Mark n) (apart : load ≠ exit) (s)
    (k : Nat → Trace n Nat) :
    handle (cell load save) s ((read load save exit).bind k) =
      handle (cell load save) s (k s) := by
  simp [read_exact _ _ _ apart,send,Trace.bind,handle,cell,Source.get]

theorem write_then (load save : Mark n) (s)
    (f : Nat → Trace n Nat) (k : Nat → Trace n Nat) :
    handle (cell load save) s ((modify load save f).bind k) =
      handle (cell load save) s ((f s).bind fun v => .ask save v k) := by
  simp [modify,send,Trace.assoc,Trace.bind,cell,handle,Source.get]

theorem pure_update (load save : Mark n) (apart : save ≠ load) (s)
    (f : Nat → Nat) (k : Nat → Trace n Nat) :
    handle (cell load save) s ((modify load save (fun v => .ret (f v))).bind k) =
      handle (cell load save) (f s) (k 0) := by
  rw [write_then]
  simp [Trace.bind,handle,cell,apart,Source.get]

theorem suspend_update (load save other : Mark n) (apart : save ≠ load)
    (p : other ≠ load) (q : other ≠ save) (s) (reply : Nat → Nat → Nat)
    (k : Nat → Trace n Nat) :
    handle (cell load save) s
        ((modify load save (fun x => .ask other x fun y => .ret (reply x y))).bind k) =
      .ask other s (fun y => handle (cell load save) (reply s y) (k 0)) := by
  rw [write_then]
  simp [Trace.bind,handle,cell,p,q,apart,Source.get]

end Fresh.Effect.Fold
