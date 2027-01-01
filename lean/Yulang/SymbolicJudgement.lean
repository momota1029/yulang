import Std

/-!
# Eliminating private intermediate ports in pure expression judgements

The external valuation fixes all shared ports, including the interfaces
of opaque operations. Local variables use de Bruijn indices. A let can
use its argument at many sites or at none. Only the output of the child
is substituted. Its obligations are retained once at the binding site.

This model compares feasibility and the least output in a preorder.
It makes no claim about observing intermediate ports, execution order,
representations, effects, or the choice of a diagnostic.
-/
namespace Yulang.SymbolicJudgement

class Domain (T : Type) where
  le : T → T → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  join : T → T → T
  join_le : ∀ x y z, le (join x y) z ↔ le x z ∧ le y z

local infix:50 " ⊑ " => Domain.le

inductive Value (P T : Type) where
  | port (i : P)
  | lit (t : T)
  | join (x y : Value P T)

inductive Expr (P T R : Type) where
  | var (i : Nat)
  | lit (t : T)
  | residual (out : P) (rule : R)
  | forward (x : Expr P T R)
  | choose (x y : Expr P T R)
  | check (x : Expr P T R) (cap : Value P T)
  | letE (rhs body : Expr P T R)

inductive Guard (P T R : Type) where
  | yes
  | residual (rule : R)
  | check (x cap : Value P T)
  | both (a b : Guard P T R)

structure Code (P T R : Type) where
  out : Value P T
  guard : Guard P T R

variable {P T R : Type}

def push {A : Type} (x : A) (env : Nat → A) : Nat → A
  | 0 => x
  | i+1 => env i

/-- Each child is compiled once. A symbolic expression can be shared
by all occurrences of the same local variable. -/
def compile (env : Nat → Value P T) : Expr P T R → Code P T R
  | .var i => ⟨env i, .yes⟩
  | .lit t => ⟨.lit t, .yes⟩
  | .residual i r => ⟨.port i, .residual r⟩
  | .forward x => compile env x
  | .choose x y =>
    let a := compile env x
    let b := compile env y
    ⟨.join a.out b.out, .both a.guard b.guard⟩
  | .check x cap =>
    let a := compile env x
    ⟨a.out, .both a.guard (.check a.out cap)⟩
  | .letE rhs body =>
    let a := compile env rhs
    let b := compile (push a.out env) body
    ⟨b.out, .both a.guard b.guard⟩

variable [Domain T] (ρ : P → T) (permit : R → (P → T) → Prop)

def Value.read : Value P T → T
  | .port i => ρ i
  | .lit t => t
  | .join a b => Domain.join (Value.read a) (Value.read b)

def Guard.Holds : Guard P T R → Prop
  | .yes => True
  | .residual r => permit r ρ
  | .check a b => a.read ρ ⊑ b.read ρ
  | .both a b => Guard.Holds a ∧ Guard.Holds b

/-- Each existential is a fresh port. Its producers constrain it from
below. All uses of a let-bound port read the same assignment. -/
def Fresh (env : Nat → T) : Expr P T R → T → Prop
  | .var i, z => env i ⊑ z
  | .lit t, z => t ⊑ z
  | .residual i r, z => permit r ρ ∧ ρ i ⊑ z
  | .forward x, z => ∃ i, Fresh env x i ∧ i ⊑ z
  | .choose x y, z => ∃ i j, Fresh env x i ∧ Fresh env y j ∧ i ⊑ z ∧ j ⊑ z
  | .check x cap, z => ∃ i, Fresh env x i ∧ i ⊑ cap.read ρ ∧ i ⊑ z
  | .letE x y, z => ∃ i, Fresh env x i ∧ Fresh (push i env) y z

/-- Only lexical inputs are narrowed. The cap and all opaque ports
are external, so they have the same value in both judgements. -/
theorem narrow {a b : Nat → T} (le : ∀ i, a i ⊑ b i) {e : Expr P T R} {z : T}
    (h : Fresh ρ permit b e z) : Fresh ρ permit a e z := by
  induction e generalizing a b z with
  | var i => exact Domain.trans (le i) h
  | lit | residual => exact h
  | forward _ ih =>
    obtain ⟨i, hi, out⟩ := h
    exact ⟨i, ih le hi, out⟩
  | choose _ _ left right =>
    obtain ⟨i, j, hi, hj, out⟩ := h
    exact ⟨i, j, left le hi, right le hj, out⟩
  | check _ _ ih =>
    obtain ⟨i, hi, rest⟩ := h
    exact ⟨i, ih le hi, rest⟩
  | letE _ _ rhs body =>
    obtain ⟨i, hi, rest⟩ := h
    exact ⟨i, rhs le hi, body (by intro n; cases n with
      | zero => exact Domain.refl i
      | succ n => exact le n) rest⟩

def readEnv (env : Nat → Value P T) : Nat → T := fun i => (env i).read ρ

private theorem read_push (env : Nat → Value P T) (x : Value P T) :
    readEnv ρ (push x env) = push (x.read ρ) (readEnv ρ env) := by
  funext i
  cases i <;> rfl

theorem compile_iff (env : Nat → Value P T) (e : Expr P T R) (z : T) :
    Fresh ρ permit (readEnv ρ env) e z ↔
      (compile env e).guard.Holds ρ permit ∧ (compile env e).out.read ρ ⊑ z := by
  induction e generalizing env z with
  | var | lit | residual => simp [Fresh, compile, Guard.Holds, Value.read, readEnv]
  | forward _ ih =>
    simp only [Fresh, compile, ih]
    exact ⟨fun ⟨_, ⟨req, le⟩, h⟩ => ⟨req, Domain.trans le h⟩,
      fun ⟨req, h⟩ => ⟨_, ⟨req, Domain.refl _⟩, h⟩⟩
  | choose _ _ left right =>
    simp only [Fresh, compile, Guard.Holds, Value.read, Domain.join_le, left, right]
    constructor
    · rintro ⟨_, _, ⟨a, x⟩, ⟨b, y⟩, p, q⟩
      exact ⟨⟨a, b⟩, Domain.trans x p, Domain.trans y q⟩
    · rintro ⟨⟨a, b⟩, p, q⟩
      exact ⟨_, _, ⟨a, Domain.refl _⟩, ⟨b, Domain.refl _⟩, p, q⟩
  | check _ _ ih =>
    simp only [Fresh, compile, Guard.Holds, ih]
    exact ⟨fun ⟨_, ⟨req, le⟩, cap, out⟩ =>
      ⟨⟨req, Domain.trans le cap⟩, Domain.trans le out⟩,
      fun ⟨⟨req, cap⟩, out⟩ => ⟨_, ⟨req, Domain.refl _⟩, cap, out⟩⟩
  | letE x y rhs body =>
    simp only [Fresh, compile, Guard.Holds, rhs, and_assoc]
    rw [← body, read_push]
    constructor
    · rintro ⟨i, req, le, rest⟩
      refine ⟨req, narrow ρ permit ?_ rest⟩
      intro n
      cases n with
      | zero => exact le
      | succ => exact Domain.refl _
    · rintro ⟨req, rest⟩
      exact ⟨_, req, Domain.refl _, rest⟩

/-- A binding keeps its obligations even if the body never reads it. -/
theorem substitute (env : Nat → Value P T) (rhs body : Expr P T R) (z : T) :
    Fresh ρ permit (readEnv ρ env) (.letE rhs body) z ↔
      (compile env rhs).guard.Holds ρ permit ∧
      Fresh ρ permit (push ((compile env rhs).out.read ρ) (readEnv ρ env)) body z := by
  rw [compile_iff, ← read_push, compile_iff]
  simp only [compile, Guard.Holds, and_assoc]

theorem discard (env : Nat → Value P T) (x : Expr P T R) (c z : T) :
    Fresh ρ permit (readEnv ρ env) (.letE x (.lit c)) z ↔
      (compile env x).guard.Holds ρ permit ∧ c ⊑ z := by
  rw [substitute, Fresh]

theorem guard_iff (env : Nat → Value P T) (e : Expr P T R) :
    (compile env e).guard.Holds ρ permit ↔ ∃ z, Fresh ρ permit (readEnv ρ env) e z := by
  simp only [compile_iff]
  exact ⟨fun h => ⟨_, h, Domain.refl _⟩, fun ⟨_, h, _⟩ => h⟩

/-- Feasibility suffices. No antisymmetry or totality is needed. -/
theorem least (env : Nat → Value P T) (e : Expr P T R)
    (possible : ∃ z, Fresh ρ permit (readEnv ρ env) e z) :
    Fresh ρ permit (readEnv ρ env) e ((compile env e).out.read ρ) ∧
      ∀ z, Fresh ρ permit (readEnv ρ env) e z → (compile env e).out.read ρ ⊑ z := by
  simp only [compile_iff] at possible ⊢
  obtain ⟨_, req, _⟩ := possible
  exact ⟨⟨req, Domain.refl _⟩, fun _ h => h.2⟩

end Yulang.SymbolicJudgement
