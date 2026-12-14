import Fresh.ScriptStateRows

/-! A source fragment exported by the row solver. The reply and state
    arguments of a reinstallation are pure. The two sides of a sum may
    independently resume, reinstall or send. -/
namespace Fresh.Effect.ScriptRows.StateRows.Source
open CollectorCheck ScriptHandlerState

inductive Scalar where
  | lit (v : Nat)
  | state
  | add (a b : Scalar)
  | mul (a b : Scalar)

def Scalar.eval (s : Nat) : Scalar → Nat
  | .lit v => v
  | .state => s
  | .add a b => a.eval s + b.eval s
  | .mul a b => a.eval s * b.eval s

inductive Expr where
  | pure (v : Scalar)
  | send (op : Pair)
  | bare (a : Scalar)
  | again (a s : Scalar)
  | add (a b : Expr)

namespace Expr
variable {n : Nat} (s : Nat)
  (k : Nat → Trace n Nat) (install : Nat → Args 1 Nat → Trace n Nat)

/-- Evaluation directly on expressions, with the original argument
    vector in scope after a resumption returns. -/
def eval : Expr → Trace n Nat
  | .pure v => .ret (v.eval s)
  | .send op => .ask (raw (key op)) 0 .ret
  | .bare a => k (a.eval s)
  | .again a t => install (a.eval s) fun _ => t.eval s
  | .add a b => (eval a).bind fun x =>
      (eval b).bind fun y => .ret (x+y)

abbrev Arm := Code 1 Nat Nat Nat

def lower : Expr → (Nat → Arm) → Arm
  | .pure v, f => f (v.eval s)
  | .send op, f => .send (key op) 0 f
  | .bare a, f => .bare (a.eval s) f
  | .again a t, f => .again (a.eval s) (fun _ => t.eval s) f
  | .add a b, f => a.lower fun x => b.lower fun y => f (x+y)

theorem correct (e : Expr) (f : Nat → Arm) :
    (e.lower s f).eval k install = (e.eval s k install).bind fun v => (f v).eval k install := by
  induction e generalizing f with
  | add a b ia ib => simp only [lower,ia,ib,eval,Trace.assoc,Trace.bind]
  | _ => rfl

def check (r : Report) : Expr → Bool
  | .pure _ | .again .. => true
  | .send op => decide (key op ∈ r.emitted.map key)
  | .bare _ => r.excluded.isEmpty
  | .add a b => a.check r && b.check r

theorem checked (e : Expr) (r : Report) (ok : e.check r = true) (f : Nat → Arm)
    (after : ∀ v, (f v).valid r) : (e.lower s f).valid r := by
  induction e generalizing f with
  | pure v => exact after _
  | send op => exact ⟨of_decide_eq_true ok,after⟩
  | bare a => exact ⟨List.isEmpty_iff.mp ok,after⟩
  | again => exact after
  | add a b ia ib =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    exact ia ha _ fun x => ib hb _ fun y => after _

end Expr

structure Decl where
  op : Pair
  arm : Expr
  value : Scalar

namespace Decl
variable (d : Decl) (r : Report) {n : Nat}

def check :=
  (r.excluded.map key).all (fun k => decide (k = key d.op)) && d.arm.check r

def program : Program 1 Nat Nat Nat where
  matchesOp op _ _ := decide (op = key d.op)
  value _ s := d.value.eval (s 0)
  arm _ _ s := d.arm.lower (s 0) .done

theorem valid (ok : d.check r = true) : d.program.Valid r := by
  obtain ⟨covered,body⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨fun op mem _ _ => List.all_eq_true.mp covered op mem,
    fun _ _ _ _ => Expr.checked _ _ _ body _ fun _ => True.intro⟩

def handler (m : Nat) : Handler m 1 Nat Nat Nat where
  accepts op _ _ := decide (op = raw op.key) && decide (op.key = key d.op)
  value _ s := .ret (d.value.eval (s 0))
  arm _ _ s k install := d.arm.eval (s 0) k install

def interpret (s : Nat) (t : Trace n Nat) :=
  Collect.moveMarks release (run (d.handler (n+1))
    (Collect.moveMarks (admit r.mask) t) (fun _ => s))

theorem correspondence (s : Nat) (t : Trace n Nat) :
    d.program.execute r 0 (fun _ => s) t = d.interpret r s t := by
  have same : d.program.handler (n+1) = d.handler (n+1) := by
    simp only [Program.handler,program,handler,Expr.correct,Code.eval,Trace.bind_ret]
  rw [Program.execute,ScriptHandlerState.compile,same]
  rfl

theorem execution (graph : r.check = true) (ok : d.check r = true) (input : Row n)
    (s : Nat) (t : Trace n Nat) (h : safe input t) :
    safe (r.forced r.result input) (d.interpret r s t) := by
  rw [← d.correspondence]
  exact d.program.execution r graph (d.valid r ok) input _ _ _ h

end Decl
end Fresh.Effect.ScriptRows.StateRows.Source
