import Fresh.UnionOpenLiteral
import Yulang.CommonDeclarationVarianceTable

/-! Resolved comparisons of two applications of the same declaration.
    The variance comes from the formal parameter's occurrences and
    eager cycles. Independent constructions add no comparison. -/
namespace Fresh.Interval.UnionFlow.OpenFlow.Variance
open Yulang.CommonDeclarationVarianceSyntax (Program)
open Yulang.CommonDeclarationVarianceOccurrences (Universe occurrences)
open Yulang.CommonDeclarationVarianceGraph (analyze)
open Yulang.CommonDeclarationVarianceTable (Mode modeFrom mode_from_exact)
open Yulang.CommonDeclaredNominalVariance (Variance)

structure Comparison (F : Type) where
  formal : F
  left : Nat
  right : Nat

variable {I F α : Type}

def Rel (a b : Ty α) : Variance → Prop
  | .unused => True
  | .covariant => Sub a b
  | .contravariant => Sub b a
  | .invariant => a = b

def links (x : Comparison F) : Variance → Components.Graph
  | .unused => []
  | .covariant => [(x.left,x.right)]
  | .contravariant => [(x.right,x.left)]
  | .invariant => [(x.left,x.right),(x.right,x.left)]

theorem links_exact (x : Comparison F) (v) (s : Env α) :
    (∀ e ∈ links x v, Sub (s e.1) (s e.2)) ↔ Rel (s x.left) (s x.right) v := by
  cases v <;> simp [links,Rel]
  constructor
  · rintro ⟨l,r⟩
    exact funext fun a => propext ⟨l a,r a⟩
  · intro eq
    rw [eq]
    exact ⟨fun _ => id,fun _ => id⟩

def Agrees (d : Program I F) (xs : List (Comparison F)) (s : Env α) :=
  ∀ x ∈ xs, ∀ v, Mode d x.formal v → Rel (s x.left) (s x.right) v

variable [DecidableEq I] [DecidableEq F]
variable (d : Program I F) (pool : Universe I F) (xs : List (Comparison F))

def constraints : Problem α :=
  let signs := occurrences d false pool
  let blocked := analyze d pool
  {edges := xs.flatMap fun x => links x (modeFrom d signs blocked x.formal)}

theorem exact (s : Env α) :
    Models (constraints d pool xs) s ↔ Agrees d xs s := by
  let v := modeFrom d (occurrences d false pool) (analyze d pool)
  constructor
  · intro h x mem k used
    have eq : v x.formal = k := (mode_from_exact ..).mpr used
    subst k
    exact (links_exact ..).mp (fun e m => h.edge e (List.mem_flatMap.mpr ⟨x,mem,m⟩))
  · intro h
    refine ⟨by simp [constraints],?_,by simp [constraints]⟩
    intro e m
    obtain ⟨x,mem,l⟩ := List.mem_flatMap.mp m
    exact (links_exact ..).mpr (h x mem (v x.formal) ((mode_from_exact ..).mp rfl)) e l

theorem bounded : (constraints (α := α) d pool xs).edges.length ≤ 2 * xs.length := by
  let v := modeFrom d (occurrences d false pool) (analyze d pool)
  change (xs.flatMap fun x => links x (v x.formal)).length ≤ _
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h : (links x (v x.formal)).length ≤ 2 := by cases v x.formal <;> simp [links]
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add ih h

open Named

def applyTo (c : Call α) : Call α :=
  {c with caller := extend c.caller (constraints d pool xs)}

theorem principal [DecidableEq α] (c : Call α) (r) :
    (∃ m, (applyTo d pool xs c).solve = some m ∧ (sparse _).Contains m r) ↔
    ∃ s out, Typed c.caller c.needs s ∧ Agrees d xs s ∧
      (∃ b, Models c.body b) ∧ (∀ u ∈ c.uses, Admit c.body u (s u.param) out) ∧
      (∀ i, Sub (out i) (r i)) ∧
      ∀ x ∈ c.expected, ∀ v, out x.1 v → Meets s x.2 v := by
  rw [Call.principal]
  simp only [applyTo,Call.Supports,Typed,extend_eq,within,exact,and_assoc,and_left_comm,and_comm]

end Fresh.Interval.UnionFlow.OpenFlow.Variance
