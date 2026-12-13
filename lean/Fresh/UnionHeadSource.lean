import Fresh.UnionHeadCost

/-! Resolved unary syntax ahead of head inference. Slots, declaration
    owners and arm targets are known. There is no result annotation on a
    call, a branch, a read, a binding, an arm or a function. -/
namespace Fresh.Interval.UnionFlow.Returns.Heads
open Fresh.Mono (Index)

inductive Raw where
  | scalar (e : Expr)
  | read (x : Nat)
  | bind (a b : Raw)
  | make (x owner tag : Nat) (arg : Option Expr)
  | branch (x : Nat) (test : Expr) (yes no : Raw)
  | jump (x i : Nat) (arg : Expr)
  | cases (x owner : Nat) (arms : Array Nat) (arg : Raw)
  | abort (x : Nat) (msg : Expr)

def Raw.slot : Raw → Nat
  | .scalar e => e.slot
  | .read x | .make x .. | .branch x .. | .jump x .. | .cases x .. | .abort x .. => x
  | .bind _ b => b.slot

structure Function where
  param : Nat
  body : Raw

structure Source where
  names : List Nat
  defs : Nat → Function
  catalog : Catalog
  demands : RoleDemand.Scope := {}

def Source.result (m : Source) (i : Nat) := (m.defs i).body.slot

/-- Sharing the left-hand side of a let means that all its uses
    refer to that slot. A source without a returning path forces
    nothing. The original interval rules still type all the arguments. -/
def Flow (s : Env) (x y : Nat) := ∀ k, s x = some k → s y = some k

def Raw.Requires (result : Nat → Nat) (s : Env) : Raw → Prop
  | .scalar e => s e.slot = some .scalar
  | .make x o .. => s x = some (.named o)
  | .read _ | .abort .. => True
  | .bind a b => a.Requires result s ∧ b.Requires result s
  | .branch x _ a b => a.Requires result s ∧ b.Requires result s ∧ Flow s a.slot x ∧ Flow s b.slot x
  | .jump x i _ => Flow s (result i) x
  | .cases x _ fs a => a.Requires result s ∧ ∀ i ∈ fs.toList, Flow s (result i) x

def Raw.Rule (m : Source) (s : Env) (a : Raw) := a.Requires m.result s

def Source.Rules (m : Source) (s : Env) :=
  ∀ i ∈ m.names, s (m.defs i).param = some .scalar ∧ (m.defs i).body.Rule m s

def Problem.seed (i : Nat) (k : Kind) (p : Problem) : Problem :=
  {p with seeds := (i,k)::p.seeds}
def Problem.edge (i j : Nat) (p : Problem) : Problem :=
  {p with edges := (i,j)::p.edges}

def arms (m : Source) (x : Nat) (fs : List Nat) (p : Problem) :=
  fs.foldr (fun i => Problem.edge (m.result i) x) p

def Raw.collect (m : Source) : Raw → Problem → Problem
  | .scalar e,p => p.seed e.slot .scalar
  | .make x o ..,p => p.seed x (.named o)
  | .read _,p | .abort ..,p => p
  | .bind a b,p => a.collect m (b.collect m p)
  | .branch x _ a b,p => a.collect m (b.collect m ((p.edge b.slot x).edge a.slot x))
  | .jump x i _,p => p.edge (m.result i) x
  | .cases x _ fs a,p => a.collect m (arms m x fs.toList p)

def Source.problem (m : Source) : Problem :=
  m.names.foldr (fun i p => ((m.defs i).body.collect m p).seed (m.defs i).param .scalar) {}

theorem seed_eq (i k p s) :
    (Problem.seed i k p).Model s ↔ s i = some k ∧ p.Model s := by
  simp only [Problem.Model,Problem.seed,Contains,List.forall_mem_cons,and_assoc]

theorem edge_eq (i j p s) :
    (Problem.edge i j p).Model s ↔ Flow s i j ∧ p.Model s := by
  have cl : Closed ((i,j)::p.edges) s ↔ Flow s i j ∧ Closed p.edges s := by
    constructor
    · exact fun h => ⟨h i j (.head _),fun x y e => h x y (.tail _ e)⟩
    · rintro ⟨h,c⟩ x y e
      rcases List.mem_cons.mp e with eq|mem
      · cases eq; exact h
      · exact c _ _ mem
  simp only [Problem.Model,Problem.edge,cl,and_left_comm]

theorem arms_eq (m x fs p s) :
    (arms m x fs p).Model s ↔ (∀ i ∈ fs, Flow s (m.result i) x) ∧ p.Model s := by
  induction fs with
  | nil => simp [arms]
  | cons i fs ih =>
    unfold arms at ih ⊢
    simp only [List.foldr_cons,List.forall_mem_cons,edge_eq,ih,and_assoc]

theorem Raw.collect_eq (m a p s) :
    (collect m a p).Model s ↔ a.Rule m s ∧ p.Model s := by
  induction a generalizing p <;>
    simp only [Rule] at * <;> simp only [collect,Requires, *,seed_eq,edge_eq,arms_eq,true_and,and_assoc]

theorem Source.model (m : Source) (s) : m.problem.Model s ↔ m.Rules s := by
  unfold problem Rules
  generalize m.names = ns
  induction ns with
  | nil => simp [Problem.Model,Contains,Closed]
  | cons i ns ih =>
    simp only [List.foldr_cons,seed_eq,Raw.collect_eq,ih,List.forall_mem_cons,and_assoc]

def place (s : Env) (i : Nat) : Place := ⟨(s i).getD .scalar,i⟩

/-- Bottom has the ordinary scalar representation until the caller
    needs another head. The interval solver checks the empty result.
    The coercion emits no code. -/
def adapt (s : Env) (slot : Nat) (out : Place) (a : Term) : Term :=
  if (s slot).isNone && out.kind != .scalar then .absurd out a else a

def Raw.lower (m : Source) (s : Env) : Raw → Term
  | .scalar e => .scalar e
  | .read x => .read (place s x)
  | .bind a b => .bind (a.lower m s) (b.lower m s)
  | .make x o tag a => .make x o tag a
  | .branch x c a b =>
    let r := place s x
    .branch r c (adapt s a.slot r (a.lower m s)) (adapt s b.slot r (b.lower m s))
  | .jump x i a => .jump (place s x) i a
  | .cases x o fs a =>
    let r := place s x
    let scratch : Place := ⟨.named o,x + (ports m.catalog r.kind).length⟩
    .cases r o fs (adapt s a.slot scratch (a.lower m s))
      (fs.map fun i => (s (m.result i)).isNone)
  | .abort x e => .abort (place s x) e

def Source.lower (m : Source) (s : Env) : Returns.Module where
  names := m.names
  defs := ⟨fun i => ⟨(m.defs i).param,(m.defs i).body.lower m s⟩,m.demands⟩
  catalog := m.catalog

theorem Raw.placed {m s a} (h : Rule m s a) : (a.lower m s).place = place s a.slot := by
  induction a with
  | scalar e =>
    change s e.slot = some .scalar at h
    simp [lower,Term.place,slot,place,Place.scalar,h]
  | make x o tag arg =>
    change s x = some (.named o) at h
    simp [lower,Term.place,slot,place,h]
  | bind _ _ _ ih => exact ih h.2
  | _ => rfl

namespace Source
variable (m : Source)

def discover := m.problem.run.marks.map Index.read

theorem discovered {s} (ok : m.discover = some s) : Least m.Rules s := by
  unfold discover at ok
  rw [m.problem.measured.1] at ok
  obtain ⟨t,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  have eq : m.problem.Model = m.Rules := funext fun s => propext (m.model s)
  rw [← eq]
  exact m.problem.solved h

theorem discovery : (∃ s, m.discover = some s) ↔ ∃ s, m.Rules s := by
  unfold discover
  rw [m.problem.measured.1]
  simp only [Option.map_eq_some_iff,← m.model,← m.problem.complete]
  constructor
  · rintro ⟨_,t,h,_⟩; exact ⟨t,h⟩
  · rintro ⟨t,h⟩; exact ⟨_,t,h,rfl⟩

theorem canonical (s) : m.discover = some s ↔ Least m.Rules s := by
  refine ⟨m.discovered,fun h => ?_⟩
  obtain ⟨t,e⟩ := m.discovery.mpr ⟨s,h.1⟩
  exact e.trans (congrArg some (unique (m.discovered e) h))

theorem reorder (ns : List Nat) (h : ∀ i, i ∈ m.names ↔ i ∈ ns) :
    m.discover = ({m with names := ns} : Source).discover := by
  let other := {m with names := ns}
  have eq (s) : m.problem.Model s ↔ other.problem.Model s := by
    rw [m.model,other.model]
    have invariant (a : Raw) : a.Rule m s ↔ a.Rule other s := by
      rfl
    unfold Rules
    simp only [invariant]
    simp only [other,h]
  unfold discover
  simp only [Problem.measured]
  exact m.problem.congruent eq

end Source
end Fresh.Interval.UnionFlow.Returns.Heads
