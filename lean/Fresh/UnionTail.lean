import Fresh.UnionPacked

/-! A producer returns a computation to its caller. A jump forwards
    that computation without installing another handler. A scalar call
    instead asks for the result under the callee's handler context.
    A context uses a single set of choices for every reachable exit. -/
namespace Fresh.Interval.UnionFlow.Tail
open Fresh.Effect.Branch (Term Summary)
open Fresh.Effect.Branch.Method (Body Step)
variable {n : Nat}

inductive Tree (n : Nat) where
  | leaf (slot : Nat) (code : Term n)
  | jump (slot target : Nat) (arg : Expr)
  | split (slot : Nat) (cond : Expr) (yes no : Tree n)

def Tree.edges : Tree n → List Nat
  | .leaf .. => []
  | .jump _ f _ => [f]
  | .split _ _ l r => l.edges ++ r.edges

def Tree.leaves : Tree n → List (Term n)
  | .leaf _ t => [t]
  | .jump .. => []
  | .split _ _ l r => l.leaves ++ r.leaves

inductive Part (n : Nat) where
  | scalar (expr : Expr)
  | producer (root : Nat) (tree : Tree n)

def Part.root : Part n → Option Nat
  | .scalar _ => none
  | .producer i _ => some i

def Part.edges : Part n → List Nat
  | .scalar _ => []
  | .producer _ t => t.edges

def Part.leaves : Part n → List (Term n)
  | .scalar _ => []
  | .producer _ t => t.leaves

structure UnitDef (n : Nat) where
  param : Nat
  part : Part n

structure Package (n : Nat) where
  names : List Nat
  decl : Nat → UnitDef n
  steps : Nat → List (Step n)
  fuel : Nat

namespace Package
variable (p : Package n)

def roots := (p.names.filterMap fun i => (p.decl i).part.root).eraseDups

def graph : Components.Graph :=
  p.names.flatMap fun i => (p.decl i).part.edges.map (i,·)

theorem graph_iff (i j) :
    (i,j) ∈ p.graph ↔ i ∈ p.names ∧ j ∈ (p.decl i).part.edges := by
  simp [graph]

/-- The seed is a caller's receiver, before selecting any method. -/
def scan (r : Nat) := walk p.graph [] [r]

theorem visited (r i) : i ∈ (p.scan r).seen ↔ Components.Path p.graph r i := by
  change i ∈ reach p.graph [r] ↔ _
  simp only [path,List.mem_singleton,exists_eq_left]

theorem pops (r) : (p.scan r).pops ≤ 1 + p.graph.length :=
  linear _ [r]

theorem total_pops : (p.roots.map fun r => (p.scan r).pops).sum ≤
    p.roots.length * (1 + p.graph.length) := by
  generalize p.roots = rs
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := p.pops r
    omega

def exits (r : Nat) :=
  (p.scan r).seen.flatMap fun i => (p.decl i).part.leaves

theorem exit_iff (r t) : t ∈ p.exits r ↔
    ∃ i, Components.Path p.graph r i ∧ t ∈ (p.decl i).part.leaves := by
  simp only [exits,List.mem_flatMap,visited]

def Coherent := ∀ i ∈ p.names, ∀ j ∈ (p.decl i).part.edges,
  (p.decl j).part.root = (p.decl i).part.root

def coherent := p.names.all fun i => (p.decl i).part.edges.all fun j =>
  decide ((p.decl j).part.root = (p.decl i).part.root)

theorem coherent_iff : p.coherent = true ↔ p.Coherent := by
  simp [coherent,Coherent]

theorem same_root (ok : p.Coherent) {r i} (h : Components.Path p.graph r i) :
    (p.decl i).part.root = (p.decl r).part.root := by
  induction h with
  | refl => rfl
  | next _ e ih =>
    obtain ⟨m,a⟩ := (p.graph_iff ..).mp e
    exact (ok _ m _ a).trans ih

end Package

end Fresh.Interval.UnionFlow.Tail
