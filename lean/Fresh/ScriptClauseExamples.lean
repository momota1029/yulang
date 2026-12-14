import Fresh.ScriptClauseProgram

/-! Corresponding cases in examples/README.md and script_rows/clauses.rs.
    Keep the guard, the two continuations and their results observable. -/
namespace Fresh.Effect.ScriptRows.Clauses.Examples
open OpenRecord

def choose : Key := ⟨0,0⟩
def log : Key := ⟨1,0⟩

def guarded : Program Nat Nat Nat where
  action := .send choose id
  value := .pure Prod.snd
  guard _ := .bind (.send log Prod.snd) (.pure fun t => t.2 != 0)
  body i := .pure fun _ => if i = 4 then 5 else 6
  ops := [⟨choose,.total,some 3,4⟩,⟨choose,.total,none,5⟩]
  start := 1
  normal := 2
  result := 6

def base : Context Nat := ⟨{},[],⟨[],[]⟩,[],0,6,0,6⟩

def keys (p : Program Nat Nat Nat) :=
  p.operations [] base (Form.empty (κ := Nat)) [] (.known []) (fun _ => .glob)

theorem effects : keys guarded = some [log] := by decide +kernel

theorem twice (x : Nat) :
    (guarded.run (n := 1) x).handle (raw log) (fun _ => true) .ret
      (fun _ k => (k 1).bind fun a => (k 0).bind fun b => .ret (a+b)) = .ret 11 := by rfl

def total : Program Nat Nat Nat := { guarded with
  guard := fun _ => .pure fun t => t.2 != 0 }

theorem empty : keys total = some [] := by decide +kernel

theorem returns (x n : Nat) : ∃ v, total.run (n := n+1) x = .ret v :=
  total.closed [] base (Form.empty (κ := Nat)) [] (.known []) (fun _ => .glob)
    (fun _ => rfl) empty x

/-- The guard itself resumes the action. Even the unconditional second
    arm cannot discharge the second choose on this unwrapped path. -/
def shallow : Program Nat Nat Nat := { guarded with
  action := .bind (.send choose id) (.send choose Prod.snd)
  guard := fun _ => .bind (.resume fun _ => 7) (.pure fun t => t.2 != 0) }

theorem keeps : choose ∈ (keys shallow).getD [] := by decide +kernel

theorem next (x : Nat) :
    shallow.run (n := 1) x = .ask (raw choose) 7
      (fun y => if y != 0 then .ret 5 else .ret 6) := by rfl

end Fresh.Effect.ScriptRows.Clauses.Examples
