import Fresh.UnionInstanceRun

/-! Tail calls in the loaded scalar image. A jump contains the new
    destination and argument only. Even on a jump the logical call
    depth decreases, so clients can keep observing the same timeout. -/
namespace Fresh.Interval.UnionFlow.Specialize.Frame

inductive Transfer where
  | done (result : Outcome)
  | jump (operand : Nat) (arg : Value)
  deriving Repr

def finish (f : Runner) : Transfer → Outcome
  | .done x => x
  | .jump i v => f i v

def bind (x : Outcome) (k : Value → Transfer) : Transfer :=
  match x with
  | .ok v => k v
  | other => .done other

theorem finish_bind (f x k) :
    finish f (bind x k) = x.bind fun v => finish f (k v) := by
  cases x <;> rfl

/-- No other operand and no remaining computation require the caller. -/
def resume (f : Runner) (k : Code) (vs : List Value)
    (next : Value → Transfer) (x : Transfer) : Transfer :=
  match k,vs with
  | .ret,[] => x
  | _,_ => bind (finish f x) next

theorem finish_resume (f s k vs next x)
    (h : ∀ v, finish f (next v) = exec f s k (v::vs)) :
    finish f (resume f k vs next x) =
      (finish f x).bind fun v => exec f s k (v::vs) := by
  cases k <;> cases vs <;> simp only [resume,finish_bind,h]
  exact (bind_ok _).symm

def select (v : Value) (yes no : Unit → Transfer) : Transfer :=
  match v with
  | .bit true => yes ()
  | .bit false => no ()
  | _ => .done .stuck

theorem finish_select (f v a b) :
    finish f (select v a b) = choose v (fun u => finish f (a u)) (fun u => finish f (b u)) := by
  cases v with
  | bit b => cases b <;> rfl
  | _ => rfl

def enter (f : Runner) (s : Store) : Code → List Value → Transfer
  | .ret,[v] => .done (.ok v)
  | .push v k,vs => enter f s k (v::vs)
  | .action p k,vs => bind ((p.map Payload.execute).getD .stuck) fun v => enter f s k (v::vs)
  | .load i k,vs => enter f s k (s i::vs)
  | .save i b k,v::vs =>
    resume f k vs (fun w => enter f s k (w::vs)) (enter f (put s i v) b [])
  | .call i k,v::vs => resume f k vs (fun w => enter f s k (w::vs)) (.jump i v)
  | .op op k,w::v::vs => bind (binary op v w) fun u => enter f s k (u::vs)
  | .test a b k,v::vs => resume f k vs (fun w => enter f s k (w::vs))
      (select v (fun _ => enter f s a []) (fun _ => enter f s b []))
  | .index r k,v::vs => bind (r.read s v) fun w => enter f s k (w::vs)
  | .cast c k,v::vs => enter f s k (c.run v::vs)
  | .display k,v::vs => enter f s k (.text (showValue v)::vs)
  | .stop,v::_ => .done (stop v)
  | _,_ => .done .stuck

theorem enter_eq (f s c vs) : finish f (enter f s c vs) = exec f s c vs := by
  induction c generalizing s vs with
  | ret => rcases vs with _|⟨_,_|⟨_,_⟩⟩ <;> rfl
  | push | load => simp only [enter,exec, *]
  | action => simp only [enter,exec,finish_bind, *]
  | op => rcases vs with _|⟨_,_|⟨_,_⟩⟩ <;> first | rfl | simp only [enter,exec,finish_bind, *]
  | save i b k ib ik =>
    cases vs with
    | nil => rfl
    | cons v vs => rw [enter,finish_resume f s _ _ _ _ (fun _ => ik ..),ib,exec]
  | test a b k ia ib ik =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      rw [enter,finish_resume f s _ _ _ _ (fun _ => ik ..),finish_select,exec]
      simp only [ia,ib]
  | call i k ih =>
    cases vs with
    | nil => rfl
    | cons v vs => rw [enter,finish_resume f s _ _ _ _ (fun _ => ih ..),exec,finish]
  | _ => cases vs <;> first | rfl | simp only [enter,exec,finish_bind, *]

def runImage (t : Table) : Nat → Runner
  | 0 => fun _ _ => .timeout
  | n+1 => fun pc v =>
    match t.read pc with
    | none => .stuck
    | some e =>
      let f := invoke (runImage t n)
      match enter f (fun _ => v) e.code [] with
      | .done x => x
      | .jump op w => runImage t n (resolve op w.kind) w

theorem same (t n) : runImage t n = drive t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext pc v
    rw [runImage,drive,ih]
    dsimp only
    cases t.read pc with
    | none => rfl
    | some e => exact enter_eq (invoke (drive t n)) (fun _ => v) e.code []

/-- One transition discards the caller's store, stack and return point.
    Non-tail calls inside the argument still use the given logical budget. -/
inductive Jumps (t : Table) : Nat → Nat → Value → Nat → Nat → Nat → Value → Prop where
  | stop : Jumps t n pc v 0 n pc v
  | step (hit : t.read pc = some e)
      (jump : enter (invoke (runImage t n)) (fun _ => v) e.code [] = .jump op w)
      (rest : Jumps t n (resolve op w.kind) w k m dest u) :
      Jumps t (n+1) pc v (k+1) m dest u

theorem chain {t n pc v k m dest u} (h : Jumps t n pc v k m dest u) :
    n = m + k ∧ runImage t n pc v = runImage t m dest u := by
  induction h with
  | stop => exact ⟨rfl,rfl⟩
  | step hit jump _ ih =>
    refine ⟨by omega,?_⟩
    rw [runImage]
    simp only [hit,jump]
    exact ih.2

theorem compiled {m file i a e} (ok : compile m = some file)
    (hit : (load file).read (key i a) = some e) (n) (v : Value) (arg : v.kind = a) :
    runImage (load file) n (key i a) v = run m.defs n i v ∧
    (runImage (load file) n (key i a) v).Safe (fun k => k ∈ e.returns) := by
  rw [same]
  exact Specialize.compiled ok hit n v arg

end Fresh.Interval.UnionFlow.Specialize.Frame
