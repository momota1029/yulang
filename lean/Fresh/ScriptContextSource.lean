import Fresh.ScriptContext
import Fresh.ScriptStateSource

/-! The integer projection of a singly bound handler. Each call of the
    handler contains one resume under a numeric expression. The state
    slot of Scalar denotes the hole, filled only on normal return. -/
namespace Fresh.Effect.ScriptRows.Context.Source
open StateRows CollectorCheck
open StateRows.Source (Scalar)

inductive Expr where
  | install (reply : Nat) (after : Scalar)
  | add (lhs rhs : Expr)

def Expr.lower : Expr → (Nat → Arm Nat Nat) → Arm Nat Nat
  | .install a f, next => .install a (fun x => f.eval x) next
  | .add a b, next => a.lower fun x => b.lower fun y => next (x + y)

variable {n : Nat}

def Expr.eval (again : Nat → (Nat → Nat) → Trace n Nat) : Expr → Trace n Nat
  | .install a f => again a fun x => f.eval x
  | .add a b => (a.eval again).bind fun x => (b.eval again).bind fun y => .ret (x + y)

theorem Expr.compile (e : Expr) (k : Nat → Trace n Nat)
    (again : Nat → (Nat → Nat) → Trace n Nat) (next : Nat → Arm Nat Nat) :
    (e.lower next).eval k again = (e.eval again).bind fun x => (next x).eval k again := by
  induction e generalizing next with
  | install => rfl
  | add _ _ ia ib => simp only [lower,ia,ib,eval,Trace.assoc,Trace.bind]

theorem Expr.valid (e : Expr) (r : StateRows.Report) (next : Nat → Arm Nat Nat)
    (h : ∀ x, (next x).valid r) : (e.lower next).valid r := by
  induction e generalizing next with
  | install => exact h
  | add _ _ ia ib => exact ia _ fun x => ib _ fun y => h _

structure Report where
  rows : StateRows.Report
  allowed : List Nat
  target : Pair
  expr : Expr
  value : Scalar

namespace Report
variable (c : Report)

def check := c.rows.check && c.rows.emitted.isEmpty &&
  decide (c.rows.excluded = [c.target]) && c.rows.mask.allows (key c.target) &&
  decide (c.rows.allowed = c.allowed)

def decl : Decl Nat Nat where
  test o _ := decide (o = key c.target)
  value v := c.value.eval v
  arm _ _ := c.expr.lower .done

theorem request (x : Nat) (k : Nat → Trace n Nat) :
    catchAction c.decl (.ask (raw (key c.target)) x k) =
      c.expr.eval (fun a f => catchAction c.decl (post f (k a))) := by
  rw [unfold_request,ite_eq_left (by simp [decl,raw,origin])]
  change (c.expr.lower .done).eval _ _ = _
  rw [Expr.compile]
  exact Trace.bind_ret _

theorem principal (ok : c.check = true) (input output : Row n) :
    Covers c.decl c.rows input output ↔ ∀ o, c.rows.forced c.rows.result input o → output o := by
  simp only [check,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨graph,quiet⟩,mask⟩,_⟩,_⟩ := ok
  apply Context.principal _ _ graph _ quiet _ 0
  · exact ⟨by simp [mask,decl],fun _ _ _ => c.expr.valid _ _ fun _ => True.intro⟩
  · intro o _ miss
    simp [mask] at miss
    exact ⟨0,by simp [decl,miss]⟩

def action (o : Key) : Nat → Trace n Nat
  | 0 => .ret 0
  | m+1 => .ask (raw o) 0 fun x => (action o m).bind fun y => .ret (x+y)

def result (count : Nat) : Trace 0 Nat :=
  (program c.decl).execute c.rows 0 (fun _ => []) (action (key c.target) count)

theorem link (count v : Nat) (h : c.result count = .ret v) :
    interpret (n := 0) c.decl c.rows (action (key c.target) count) = .ret v := by
  rw [← correspondence c.decl c.rows 0 (fun _ => []) rfl]
  exact h

end Report
end Fresh.Effect.ScriptRows.Context.Source
