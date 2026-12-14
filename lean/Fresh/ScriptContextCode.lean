import Fresh.ScriptContextWindows

/-! §5.3. Check the scalar instructions delayed by a wrapped resume.
    The raw result is the only initialized input to the symbolic run.
    Prove independence of every other live register, including registers
    restored from a different invocation of the same operation arm. -/
namespace Fresh.Effect.ScriptRows.Context.Code
open StateRows.Source (Scalar)

deriving instance DecidableEq for Scalar

inductive Instr where
  | lit (v : Nat)
  | read (slot : Nat)
  | add
  | mul
  | save (slot : Nat)

structure Algebra (A : Type) where
  lit : Nat → A
  add : A → A → A
  mul : A → A → A

def symbolic : Algebra Scalar := ⟨.lit, .add, .mul⟩
def numeric : Algebra Nat := ⟨id, Nat.add, Nat.mul⟩

abbrev Cells (A : Type) := Nat → Option A

def put {A : Type} (s : Cells A) (i : Nat) (x : A) : Cells A :=
  fun j => if j = i then some x else s j

/-- The return of each initializer saves its sole result. The last
    read stands for the transfer into the raw slot (or value exit). -/
def execute {A : Type} (a : Algebra A) : List Instr → Cells A → List A → Option A
  | [], _, [v] => some v
  | .lit v :: is, s, vs => execute a is s (a.lit v :: vs)
  | .read i :: is, s, vs => (s i).bind fun v => execute a is s (v :: vs)
  | .add :: is, s, y :: x :: vs => execute a is s (a.add x y :: vs)
  | .mul :: is, s, y :: x :: vs => execute a is s (a.mul x y :: vs)
  | .save i :: is, s, [v] => execute a is (put s i v) []
  | _, _, _ => none

def Agree (x : Nat) (sym : Cells Scalar) (live : Cells Nat) :=
  ∀ i v, sym i = some v → live i = some (v.eval x)

theorem Agree.write {x : Nat} {sym : Cells Scalar} {live : Cells Nat}
    (ok : Agree x sym live) (i : Nat) (v : Scalar) :
    Agree x (put sym i v) (put live i (v.eval x)) := by
  intro j w
  by_cases h : j = i
  · simp [put,h]
    intro e
    rw [e]
  · simpa [put,h] using ok j w

theorem execute_eval (x : Nat) (is : List Instr) (sym : Cells Scalar) (live : Cells Nat)
    (vs : List Scalar) (ok : Agree x sym live) (v : Scalar)
    (done : execute symbolic is sym vs = some v) :
    execute numeric is live (vs.map (Scalar.eval x)) = some (v.eval x) := by
  induction is generalizing vs sym live with
  | nil =>
    match vs with
    | [w] => simp [execute] at done; subst v; rfl
    | [] | _ :: _ :: _ => simp [execute] at done
  | cons i is ih =>
    cases i with
    | lit a => exact ih _ _ (.lit a :: vs) ok done
    | read i =>
      cases h : sym i with
      | none => simp [execute,h] at done
      | some a =>
        simp only [execute,h,Option.bind_some,ok i a h] at done ⊢
        exact ih _ _ (a :: vs) ok done
    | add | mul =>
      match vs with
      | b :: a :: rest =>
        rw [execute] at done
        simp only [List.map_cons,execute]
        exact ih _ _ _ ok done
      | [] | [_] => simp [execute] at done
    | save i =>
      match vs with
      | [w] => exact ih _ _ [] (ok.write i w) done
      | [] | _ :: _ :: _ => simp [execute] at done

structure Block where
  raw : Nat
  code : List Instr

def Block.project (b : Block) :=
  execute symbolic b.code (put (fun _ => none) b.raw .state) []

def Block.run (b : Block) (live : Nat → Nat) (x : Nat) :=
  execute numeric b.code (put (fun i => some (live i)) b.raw x) []

theorem Block.correct (b : Block) (v : Scalar) (ok : b.project = some v)
    (live : Nat → Nat) (x : Nat) : b.run live x = some (v.eval x) :=
  execute_eval x _ _ _ [] (Agree.write (fun _ _ h => by cases h) b.raw .state) _ ok

/-- The control tree records which reply and block each shot uses.
    Distinct shots can restore unrelated saved register files. -/
inductive Body where
  | install (reply : Nat) (after : Block)
  | add (l r : Body)

def Body.check : Body → Source.Expr → Bool
  | .install a b, .install y f => decide (a = y ∧ b.project = some f)
  | .add l r, .add a b => l.check a && r.check b
  | _, _ => false

abbrev Saved := Block → Nat → Nat

def Body.lower (saved : Saved) : Body → (Nat → Arm Nat Nat) → Arm Nat Nat
  | .install a b, k => .install a (fun x => (b.run (saved b) x).getD 0) k
  | .add l r, k => l.lower saved fun x => r.lower saved fun y => k (x+y)

theorem Body.correct (b : Body) (e : Source.Expr) (ok : b.check e = true)
    (saved : Saved) (k : Nat → Arm Nat Nat) : b.lower saved k = e.lower k := by
  induction b generalizing e k with
  | install a b =>
    cases e with
    | install y f =>
      obtain ⟨rfl,h⟩ := of_decide_eq_true ok
      simp only [lower,Source.Expr.lower,b.correct f h,Option.getD_some]
    | add => cases ok
  | add l r il ir =>
    cases e with
    | install => cases ok
    | add a b =>
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
      simp only [lower,Source.Expr.lower,il a hl,ir b hr]

structure Image where
  target : CollectorCheck.Pair
  arm : Body
  value : Block

def Image.check (i : Image) (c : Source.Report) :=
  c.check && decide (i.target = c.target) && i.arm.check c.expr &&
    decide (i.value.project = some c.value)

def Image.decl (i : Image) (saved : Saved) : Decl Nat Nat where
  test op _ := decide (op = CollectorCheck.key i.target)
  arm _ _ := i.arm.lower saved .done
  value x := (i.value.run (saved i.value) x).getD 0

theorem Image.correct (i : Image) (c : Source.Report) (ok : i.check c = true)
    (saved : Saved) : i.decl saved = c.decl := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,h⟩,arm⟩,val⟩ := ok
  simp only [decl,Source.Report.decl,h,i.arm.correct _ arm,i.value.correct _ val,Option.getD_some]

variable {n : Nat}
theorem Image.correspondence (i : Image) (c : Source.Report) (ok : i.check c = true)
    (saved : Saved) (t : Trace n Nat) :
    Windows.run (i.decl saved) c.rows t = interpret c.decl c.rows t := by
  rw [i.correct c ok, Windows.correspondence]

theorem Image.principal (i : Image) (c : Source.Report) (ok : i.check c = true)
    (saved : Saved) (q r : Row n) :
    (∀ t, StateRows.safe q t → StateRows.safe r (Windows.run (i.decl saved) c.rows t)) ↔
      ∀ o, c.rows.forced c.rows.result q o → r o := by
  rw [i.correct c ok]
  simp only [check,Bool.and_eq_true] at ok
  exact Windows.principal c ok.1.1.1 q r

/-- The argument of the handler is a sequence of unit requests and
    integer initializers ending at the raw value of Yield. Failure to
    read a register stays observable as none in the comparison. -/
inductive Step where
  | ask (op : CollectorCheck.Pair) (dest : Nat)
  | eval (code : List Instr) (dest : Nat)

def action (out : Nat) : List Step → Cells Nat → Trace n (Option Nat)
  | [], s => .ret (s out)
  | .ask op i :: rest, s =>
    .ask (raw (CollectorCheck.key op)) 0 fun a => action out rest (put s i a)
  | .eval is i :: rest, s =>
    match execute numeric is s [] with
    | none => .ret none
    | some v => action out rest (put s i v)

def project (t : Trace n Nat) := t.bind fun x => .ret (some x)

/-- A matching argument program produces the same result for every
    possible sequence of replies, before applying the selected handler.
    The arbitrary fallback for an invalid argument cannot affect it. -/
theorem Image.program (i : Image) (c : Source.Report) (ok : i.check c = true)
    (saved : Saved) (steps : List Step) (cells : Cells Nat) (t : Trace n Nat)
    (matchArg : action i.value.raw steps cells = project t) (fallback : Nat) :
    Windows.run (i.decl saved) c.rows
      ((action i.value.raw steps cells).bind fun x => .ret (x.getD fallback)) =
      interpret c.decl c.rows t := by
  rw [matchArg,project,Trace.assoc]
  change Windows.run (i.decl saved) c.rows (t.bind .ret) = _
  rw [Trace.bind_ret,i.correspondence c ok]

end Fresh.Effect.ScriptRows.Context.Code
