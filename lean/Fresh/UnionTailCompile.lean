import Fresh.UnionTailResolve

/-! Materialize a selected context at each terminal computation.
    Recursive jumps stay calls. Scalar expressions may invoke producers
    at their roots, where the caller consumes the pending computation. -/
namespace Fresh.Interval.UnionFlow.Tail
open Fresh.Effect.Branch (Term Summary)
open Fresh.Effect.Branch.Method (Body Step)
variable {n : Nat}

def wrap (hs : List (Body n)) (t : Term n) := hs.foldl (fun e h => h.wrap e) t

def Tree.lower (fuel : Nat) (hs : List (Body n)) (fs : Frames n) (ks : List Nat) : Tree n → Expr
  | .leaf x t => .action x (Action.prepare fuel (.action (wrap hs (plug fs ks t))))
  | .jump x f a _ => .call x f a
  | .split x c a b => .branch x c (a.lower fuel hs fs ks) (b.lower fuel hs fs ks)

def Tree.slot : Tree n → Nat
  | .leaf x _ | .jump x .. | .split x .. => x

def Tree.targets : Tree n → List Nat
  | .leaf .. => []
  | .jump _ f a _ => f :: a.targets
  | .split _ c a b => c.targets ++ a.targets ++ b.targets

def Tree.clients : Tree n → List Nat
  | .leaf .. => []
  | .jump _ _ a _ => a.targets
  | .split _ c a b => c.targets ++ a.clients ++ b.clients

def Part.lower (fuel : Nat) (c : Choices n) (fs : Frames n) : Part n → Expr
  | .scalar x => x
  | .dispatch s => s.code
  | .producer r t ks => t.lower fuel (lookup c r) fs ks

def Part.slot : Part n → Nat
  | .scalar x => x.slot
  | .dispatch s => s.val.out
  | .producer _ t _ => t.slot

def Part.targets : Part n → List Nat
  | .scalar x => x.targets
  | .dispatch s => s.code.targets
  | .producer _ t _ => t.targets

def Part.clients : Part n → List Nat
  | .scalar x => x.targets
  | .dispatch s => s.code.targets
  | .producer _ t _ => t.clients

theorem Tree.slot_eq (t : Tree n) (fuel hs fs ks) : (t.lower fuel hs fs ks).slot = t.slot := by
  cases t <;> rfl

theorem Tree.targets_eq (t : Tree n) (fuel hs fs ks) : (t.lower fuel hs fs ks).targets = t.targets := by
  induction t <;> simp [lower,Expr.targets,targets, *]

theorem Part.slot_eq (t : Part n) (fuel c fs) : (t.lower fuel c fs).slot = t.slot := by
  cases t <;> simp [lower,slot,Tree.slot_eq,Cases.Ready.correct]
  rfl

theorem Part.targets_eq (t : Part n) (fuel c fs) : (t.lower fuel c fs).targets = t.targets := by
  cases t <;> simp [lower,targets,Tree.targets_eq]

namespace Package
variable (p : Package n)

def lower (c : Choices n) : Module :=
  ⟨p.names,fun i => ⟨(p.decl i).param,(p.decl i).part.lower p.fuel c p.frames⟩⟩

def Closed := ∀ i ∈ p.names, ∀ j ∈ (p.decl i).part.targets, j ∈ p.names

def Entry (i : Nat) := (p.decl i).part.root.getD i = i

def Scoped := p.Coherent ∧ (∀ r ∈ p.roots, r ∈ p.names ∧ (p.decl r).part.root = some r ∧
    (p.decl r).part.stack = []) ∧ p.Linked ∧
  (∀ i ∈ p.names, ∀ j ∈ (p.decl i).part.clients, p.Entry j)

def scopeCheck := p.coherent &&
  (p.roots.all fun r => decide (r ∈ p.names ∧ (p.decl r).part.root = some r ∧
    (p.decl r).part.stack = [])) && p.linked &&
  (p.names.all fun i => (p.decl i).part.clients.all fun j =>
    decide ((p.decl j).part.root.getD j = j))

theorem scopeCheck_iff : p.scopeCheck = true ↔ p.Scoped := by
  simp [scopeCheck,Scoped,coherent_iff,Entry,linked_iff,and_assoc]

theorem closed_eq (c) : (p.lower c).Closed ↔ p.Closed := by
  simp only [Module.Closed,lower,Part.targets_eq,Closed]

/-- The handler context changes neither the declaration graph nor the
    allocation of type variables. -/
theorem deps_eq (c) : (p.lower c).deps = (p.lower []).deps := by
  simp only [lower,Module.deps,Part.targets_eq]

def resolve := if p.scopeCheck then p.contexts p.roots else none

def Selected (c : Choices n) := p.Scoped ∧ p.Resolves p.roots c

theorem resolved (c) : p.resolve = some c ↔ p.Selected c := by
  simp only [resolve,Selected,← scopeCheck_iff,← contexts_exact]
  split <;> simp_all

theorem resolves_congr (ns : List Nat) (same : ∀ i, i ∈ p.names ↔ i ∈ ns) :
    (∃ c, p.resolve = some c) ↔ ∃ c, ({p with names := ns} : Package n).resolve = some c := by
  have split (q : Package n) : (∃ c, q.resolve = some c) ↔
      q.Scoped ∧ (∃ c, q.Resolves q.roots c) := by
    simp only [resolved,Selected]
    exact ⟨fun ⟨c,h,k⟩ => ⟨h,c,k⟩,fun ⟨h,c,k⟩ => ⟨c,h,k⟩⟩
  simp only [split,resolves_iff,Scoped,Coherent,Linked,
    same,p.roots_eq ns same,p.exits_eq ns same]
  rfl

theorem lower_congr (ns : List Nat) (same : ∀ i, i ∈ p.names ↔ i ∈ ns)
    {a b} (x : p.resolve = some a) (y : ({p with names := ns} : Package n).resolve = some b) :
    ({p with names := ns} : Package n).lower b = ⟨ns,(p.lower a).defs⟩ := by
  have eq := p.choices_eq ns same ((p.resolved a).mp x).2 ((resolved _ b).mp y).2
  have part (t : Part n) : t.lower p.fuel b p.frames = t.lower p.fuel a p.frames := by
    cases t <;> simp only [Part.lower,eq]
  simp only [lower,part]

end Package

end Fresh.Interval.UnionFlow.Tail
