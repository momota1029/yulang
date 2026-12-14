import Fresh.ScriptContextCode

/-! §5.3. Count adjacent instances of a checked block. The counter
    replaces the saved arm registers, never the arithmetic itself. -/
namespace Fresh.Effect.ScriptRows.Context.Code.Counted
open StateRows
open StateRows.Source (Scalar)

deriving instance DecidableEq for Instr
deriving instance DecidableEq for Block

abbrev Pending := List (Block × Nat)
abbrev Live := Nat → Saved

def push (b : Block) : Pending → Pending
  | [] => [(b,1)]
  | (c,n) :: rest =>
    if b = c then (b,n+1) :: rest else (b,1) :: (c,n) :: rest

/-- The slots other than the raw input may differ on every iteration. -/
def apply (live : Live) (b : Block) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => (b.run (live n b) (apply live b n x)).getD 0

def drain (live : Live) : Pending → Nat → Nat
  | [], x => x
  | (b,n) :: rest, x => apply live b n (drain live rest x)

theorem push_correct (live : Live) (b : Block) (f : Scalar)
    (ok : b.project = some f) (fs : Pending) :
    drain live (push b fs) = f.eval ∘ drain live fs := by
  funext x
  cases fs with
  | nil => simp [push, drain, apply, b.correct f ok]
  | cons p rest =>
    obtain ⟨c,m⟩ := p
    by_cases h : b = c
    · subst c
      simp [push, drain, apply, b.correct f ok]
    · simp [push, h, drain, apply, b.correct f ok]

variable {n : Nat}

def shots (again : Nat → Block → Trace n Nat) : Body → Trace n Nat
  | .install a b => again a b
  | .add l r => (shots again l).bind fun x => (shots again r).bind fun y => .ret (x+y)

theorem shots_correct (b : Body) (e : Source.Expr) (ok : b.check e = true)
    (again : Nat → Block → Trace n Nat) (call : Nat → (Nat → Nat) → Trace n Nat)
    (step : ∀ a b f, b.project = some f → again a b = call a f.eval) :
    shots again b = e.eval call := by
  induction b generalizing e with
  | install a b =>
    cases e with
    | install y f =>
      obtain ⟨rfl,h⟩ := of_decide_eq_true ok
      exact step _ _ _ h
    | add => cases ok
  | add l r il ir =>
    cases e with
    | install => cases ok
    | add a b =>
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
      simp only [shots,Source.Expr.eval,il a hl,ir b hr]

variable (i : Image) (c : Source.Report) (live : Live)

def execute : Trace n Nat → Pending → Trace n Nat
  | .ret x, fs => .ret ((i.value.run (live 0 i.value) (drain live fs x)).getD 0)
  | .ask o x k, fs =>
    if decide (o = raw o.key) && decide (o.key = CollectorCheck.key i.target) then
      shots (fun a b => execute (k a) (push b fs)) i.arm
    else .ask o x fun a => execute (k a) fs

theorem simulation (ok : i.check c = true) (t : Trace n Nat) (fs : Pending) :
    execute i live t fs = handle c.decl t (drain live fs) := by
  simp only [Image.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,target⟩,arm⟩,val⟩ := ok
  induction t generalizing fs with
  | ret x => simp [execute,handle,Source.Report.decl,i.value.correct _ val]
  | ask o x k ih =>
    rw [execute,handle,target]
    change _ = if decide (o = raw o.key) && decide (o.key = CollectorCheck.key c.target)
      then (c.expr.lower .done).eval _ _ else _
    split
    · rw [Source.Expr.compile]
      simp only [Arm.eval,Trace.bind_ret]
      apply shots_correct _ _ arm
      intro a b f h
      rw [ih,push_correct live b f h]
    · exact congrArg (Trace.ask o x) (funext fun a => ih a _)

def run (r : StateRows.Report) (t : Trace n Nat) :=
  Collect.moveMarks release (execute i live (Collect.moveMarks (admit r.mask) t) [])

theorem correspondence (ok : i.check c = true) (t : Trace n Nat) :
    run i live c.rows t = interpret c.decl c.rows t := by
  rw [run,simulation i c live ok]
  rfl

theorem program (ok : i.check c = true) (steps : List Step) (cells : Cells Nat) (t : Trace n Nat)
    (matchArg : action i.value.raw steps cells = project t) (fallback : Nat) :
    run i live c.rows ((action i.value.raw steps cells).bind fun x => .ret (x.getD fallback)) =
      interpret c.decl c.rows t := by
  rw [correspondence i c live ok, ← i.correspondence c ok (live 0)]
  exact i.program c ok (live 0) steps cells t matchArg fallback

theorem principal (ok : i.check c = true) (q r : Row n) :
    (∀ t, safe q t → safe r (run i live c.rows t)) ↔
      ∀ o, c.rows.forced c.rows.result q o → r o := by
  simp only [correspondence i c live ok]
  simp only [Image.check,Bool.and_eq_true] at ok
  exact c.principal ok.1.1.1 q r

end Fresh.Effect.ScriptRows.Context.Code.Counted
