import Fresh.EffectFromOnce

/-! One let-bound syntactic function. Each direct use opens a fresh
    copy of its constraints. Applying a previously computed result
    retains the instance chosen at its binding. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly
open Yulang
variable {k : Nat} {S : Type}

structure Lambda where
  params : List Decl
  positional : List Nat
  body : Term

abbrev Lambda.count (f : Lambda) := f.positional.length + f.params.length

inductive Uses where
  | result (name : Nat)
  | letVal (name : Nat) (rhs : Term) (body : Uses)
  | call (name : Nat) (args : Arguments) (body : Uses)
  | apply (name fn : Nat) (arg : Term) (body : Uses)

structure Block where
  fn : Lambda
  body : Uses
  captured : Store := empty

def Uses.count (f : Lambda) : Uses → Nat
  | .result _ => 0
  | .letVal _ _ b | .apply _ _ _ b => b.count f
  | .call _ _ b => f.count + b.count f

abbrev Block.count (e : Block) := e.fn.count + e.body.count e.fn
abbrev Block.size (e : Block) := width e.count

/-- A binding remembers the arrow graph of its own instance. -/
structure Entry (k : Nat) where
  nodes : Nodes 0 k
  slot : Slot k

abbrev Locals (k : Nat) := Row (Entry k)
def plain (t : Ref k) : Entry k := ⟨fun _ => .var,⟨t,0⟩⟩
def ctx (s : Locals k) := scalars (fun i => (s i).map Entry.slot)
def tyOf : Value → Ref k
  | .num _ => int
  | .bit _ => bool
def frozen (env : Store) : Context k := fun i => (env i).map tyOf
def initial (env : Store) : Locals k := fun i => (frozen env i).map plain
def frame (env : Store) : Frame := fun i => (env i).map Returned.scalar

def Lambda.Valid (f : Lambda) (Γ : Context k) (a : Slots k f.count)
    (m : Graph 0 S) (v : Ref k → S) :=
  ∃ sig, Defines (order m v) f.positional f.body Γ f.params a sig ∧
    RegularNestedModels.Realizes (layout sig.fn.nodes) m Structural.rowLe v ∧
    ∀ p ∈ sig.params, p.Decl (order m v)

def Lambda.Instance (f : Lambda) (Γ caller : Context k) (a : Slots k f.count)
    (tag : Ref k) (args : Arguments) (m : Graph 0 S) (v : Ref k → S) (entry : Entry k) :=
  ∃ sig act input z,
    Defines (order m v) f.positional f.body Γ f.params a sig ∧
    args.Types (order m v) caller empty tag act ∧
    Supplies sig.params act.view act.call input ∧
    RegularNestedModels.Realizes (layout sig.fn.nodes) m Structural.rowLe v ∧
    Pattern.Typing sig.params (order m v) input.src ∧
    Applied sig.fn.nodes (order m v) sig.fn.root input.rest z ∧
    entry = ⟨sig.fn.nodes,⟨z,f.positional.length - args.arity⟩⟩

def Uses.Types (f : Lambda) (Γ : Context k) (tag : Ref k) (m : Graph 0 S) (v : Ref k → S)
    (s : Locals k) : (b : Uses) → Slots k (b.count f) → Slot k → Prop
  | .result i, _, z => ∃ entry, s i = some entry ∧ entry.slot = z
  | .letVal x rhs b, a, z =>
    ∃ t, rhs.Types (order m v) (ctx s) t ∧ b.Types f Γ tag m v (save s x (plain t)) a z
  | .call x args b, a, z =>
    ∃ entry, f.Instance Γ (ctx s) (first a) tag args m v entry ∧
      b.Types f Γ tag m v (save s x entry) (last a) z
  | .apply x fn arg b, a, z =>
    ∃ g, s fn = some g ∧ ∃ t, arg.Types (order m v) (ctx s) t ∧ ∃ next,
      (0 < g.slot.left ∧ Applied g.nodes (order m v) g.slot.ty [t] next.ty ∧
        next.left = g.slot.left - 1) ∧ b.Types f Γ tag m v (save s x ⟨g.nodes,next⟩) a z

def Block.Typing (e : Block) (z : Ref e.size) (n : Nat) (m : Graph 0 S) (v : Ref e.size → S) :=
  e.fn.Valid (frozen e.captured) (first (fresh e.count)) m v ∧
    e.body.Types e.fn (frozen e.captured) (token e.count) m v (initial e.captured)
      (last (fresh e.count)) ⟨z,n⟩

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly
