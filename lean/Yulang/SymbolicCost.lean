import Yulang.SymbolicJudgement

/-!
# Private ports and symbolic result points

Count the existential ports in Fresh separately from its externally
supplied result. The instrumented compiler records the symbolic value
at each literal or join it constructs. Reading a variable, using a fixed
port, or forwarding a result only uses an existing value. Check caps and
the initial environment are inputs. Guard nodes, time and bytes are
outside this count.
-/
namespace Yulang.SymbolicJudgement.Cost

variable {P T R : Type}
local notation "E" => Expr P T R
local notation "V" => Value P T

def privatePorts : E → Nat
  | .var _ | .lit _ | .residual .. => 0
  | .forward x | .check x _ => privatePorts x + 1
  | .choose x y => privatePorts x + privatePorts y + 2
  | .letE x y => privatePorts x + privatePorts y + 1

/-- Result positions that already have a value to refer to. A let has
no result position of its own, as its body supplies the result. -/
def reused : E → Nat
  | .var _ | .residual .. => 1
  | .lit _ => 0
  | .forward x | .check x _ => reused x + 1
  | .choose x y | .letE x y => reused x + reused y

def record (env : Nat → V) : E → Array V → Code P T R × Array V
  | .var i, a => (⟨env i, .yes⟩, a)
  | .lit t, a => (⟨.lit t, .yes⟩, a.push (.lit t))
  | .residual i r, a => (⟨.port i, .residual r⟩, a)
  | .forward x, a => record env x a
  | .check x cap, a =>
    let (p, b) := record env x a
    (⟨p.out, .both p.guard (.check p.out cap)⟩, b)
  | .choose x y, a =>
    let (p, b) := record env x a
    let (q, c) := record env y b
    let out := Value.join p.out q.out
    (⟨out, .both p.guard q.guard⟩, c.push out)
  | .letE x y, a =>
    let (p, b) := record env x a
    let (q, c) := record (push p.out env) y b
    (⟨q.out, .both p.guard q.guard⟩, c)

theorem record_exact (env : Nat → V) (e : E) (a : Array V) :
    (record env e a).1 = compile env e := by
  induction e generalizing env a <;> simp [record, compile, *]

/-- The extra one on the right counts the root supplied to Fresh.
In particular an isolated literal has zero private ports and one result. -/
theorem balance (env : Nat → V) (e : E) (a : Array V) :
    (record env e a).2.size + reused e = a.size + privatePorts e + 1 := by
  induction e generalizing env a with
  | var | lit | residual => simp [record, reused, privatePorts]
  | forward x ih | check x _ ih =>
    have h := ih env a
    simp only [record, reused, privatePorts]
    omega
  | choose x y left right =>
    have h := left env a
    have k := right env (record env x a).2
    simp only [record, reused, privatePorts, Array.size_push]
    omega
  | letE x y left right =>
    have h := left env a
    have k := right (push (record env x a).1.out env) (record env x a).2
    simp only [record, reused, privatePorts]
    omega

def chain (x : E) : Nat → E
  | 0 => x
  | n+1 => .forward (chain x n)

theorem chain_exact (env : Nat → V) (x : E) (n : Nat) (a : Array V) :
    privatePorts (chain x n) = privatePorts x + n ∧
    record env (chain x n) a = record env x a := by
  induction n with
  | zero => simp [chain]
  | succ n ih => simp [chain, privatePorts, record, ih.1, ih.2, Nat.add_assoc]

def duplicate (t : T) : Nat → E
  | 0 => .lit t
  | n+1 => .letE (duplicate t n) (.choose (.var 0) (.var 0))

def leaves : V → Nat
  | .lit _ | .port _ => 1
  | .join x y => leaves x + leaves y

/-- Repeatedly use both occurrences of the same binding. Compare the
number of recorded points with the leaves of the expanded output. -/
theorem duplicate_exact (env : Nat → V) (t : T) (n : Nat) (a : Array V) :
    (record env (duplicate t n : E) a).2.size = a.size + n + 1 ∧
    leaves (compile env (duplicate t n : E)).out = 2 ^ n := by
  induction n with
  | zero => simp [duplicate, record, compile, leaves]
  | succ n ih =>
    simp [duplicate, record, compile, push, leaves, ih.1, ih.2, Nat.pow_succ, Nat.mul_two,
      Nat.add_assoc]

end Yulang.SymbolicJudgement.Cost
