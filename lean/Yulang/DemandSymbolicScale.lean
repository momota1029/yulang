import Yulang.DemandDecide

/-!
# A shared arrow subject to arbitrarily many conflicting choices

The same computation must pass every use. Every alternative in isolation
is satisfiable. The last use requires a different tag. The two lower
bounds of the first use suffice to refute the whole circuit.
-/

namespace Yulang.Demand.SymbolicScale

open RecursiveEffects SignedStructural
open Inference (Comp)

abbrev E := Expr Empty Nat (Fin 0)
abbrev T := Ty 0 Nat
abbrev C := Comp (model 0 Nat)
abbrev B := Bound Unit C

def sig : Empty → Signature (model 0 Nat) Nat := Empty.elim
def idFn : E := .lam (.var 0)

def arrow (a b : T) : T := .arrow a [] b []
def int : T := .base .int
def str : T := .base .str
def other (i : Nat) : T := .variant i int
def first : T := .union (arrow int int) (arrow str str)
def last : T := .union (arrow (other 1) (other 1)) (arrow (other 2) (other 2))

def target (head tail : T) : Nat → T
  | 0 => tail
  | n + 1 => .inter head (target head tail n)

def need (t : T) : Plan C := .require 0 (t, [])

def check (t : T) :=
  Symbolic.constraints sig .full [] (.var 0) (need t) 0

def band (a b : T) : Circuit B :=
  .both (.atom (.lo () (a, []))) (.atom (.hi () (b, [])))

def unitChoice := Circuit.either (band int int) (band str str)

def problem : Nat → Circuit B
  | 0 => .either (band (other 1) (other 1)) (band (other 2) (other 2))
  | n + 1 => .both unitChoice (problem n)

private def body := Symbolic.leaf sig .full [] (.var 0)

private theorem expand (n : Nat) :
    (arrowCircuit (target first last n)).expand body 0 = some (problem n, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have base : (arrowCircuit first).expand body 0 = some (unitChoice, 0) := rfl
    rw [target, arrowCircuit, Circuit.expand, base]
    simp only [Option.bind_eq_bind, Option.bind_some, ih, problem]
    rfl

private theorem active (n : Nat) :
    (arrowCircuit (target first last n)).eval (fun _ => false) = false := by
  cases n <;> rfl

theorem compiled (n : Nat) : check (target first last n) = some (problem n, 0) := by
  change Symbolic.project sig .full [] (.var 0) (arrowCircuit (target first last n)) 0 = _
  rw [Symbolic.project, active]
  exact expand n

theorem size (n : Nat) :
    (problem n).nodeCount = 8 * n + 7 ∧ (problem n).atomCount = 4 * (n + 1) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h : unitChoice.nodeCount = 7 := rfl
    have k : unitChoice.atomCount = 4 := rfl
    rw [problem, Circuit.nodeCount, Circuit.atomCount, h, k, ih.1, ih.2]
    omega

private theorem incompatible (t : Inference.Base) (i : Nat) :
    checkComp ((.base t, []) : C) (other i, []) = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  have sub : Subtype (.base t : T) (.variant i int) := ((checkComp_iff ..).mp h).1
  cases StructuralDecisions.Comparison.complete (leRow := @RowLe 0 Nat)
    (fun h k o mem => k o (h o mem)) sub with
  | record src => cases src

private theorem fails (test : B → Bool)
    (h : ∀ i, test (.hi () (other i, [])) = false) (n : Nat) :
    (problem n).eval test = false := by
  induction n with
  | zero => simp [problem, band, Circuit.eval, h]
  | succ n ih => simp [problem, Circuit.eval, ih]

private theorem cones (q : Circuit B) (a b : C)
    (pick : Symbolic.anchors q = some (a, some b))
    (ai : q.eval (Symbolic.test a) = false) (bi : q.eval (Symbolic.relaxed a) = false)
    (astr : q.eval (Symbolic.test b) = false) (bs : q.eval (Symbolic.relaxed b) = false) :
    Symbolic.probe q = some false := by
  simp [Symbolic.probe, pick, Option.any, ai, bi, astr, bs]

theorem refute (n : Nat) : Symbolic.probe (problem (n+1)) = some false := by
  have a (t : Inference.Base) :=
    fails (Symbolic.test ((.base t, []) : C)) (fun i => incompatible t i) (n+1)
  have b (t : Inference.Base) :=
    fails (Symbolic.relaxed ((.base t, []) : C)) (fun i => incompatible t i) (n+1)
  have pick : Symbolic.anchors (problem (n+1)) = some ((int, []), some (str, [])) := rfl
  exact cones _ _ _ pick (a .int) (b .int) (a .str) (b .str)

theorem decision (n : Nat) : Symbolic.tryShared sig .full ⟨0, some 0⟩ idFn []
    (need (target first last (n+1))) = some false := by
  have eq := compiled (n+1)
  unfold check at eq
  simp [idFn, Symbolic.tryShared, eq, Symbolic.decide, refute]

theorem rejected (n : Nat) :
    ¬ Typing (model 0 Nat) (rowView 0 Nat) sig [] idFn (target first last (n+1), []) := by
  intro typed
  have known : Matches ([] : Locals C) ([] : List (Binding (model 0 Nat) Empty Nat (Fin 0))) :=
    by intro i a h; simp at h
  have impossible : false = true :=
    (Symbolic.method sig .full ⟨0, some 0⟩).exact (x := idFn)
      (uses := need (target first last (n+1))) known (decision n) |>.mpr (Method.target.mpr typed)
  contradiction

end Yulang.Demand.SymbolicScale
