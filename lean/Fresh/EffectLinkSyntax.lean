import Fresh.EffectJointPure
import Fresh.IntervalOnlineSolver

/-! A finite block of named-argument functions can use exports of an
    independently resolved recursive group. The two type systems share
    scalar calls. Neither argument nor result tags are input annotations. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Yulang Fresh.Interval

inductive Scalar where
  | int | bool
  deriving DecidableEq, Repr

def Scalar.ref {k} : Scalar → Ref k
  | .int => Nested.int
  | .bool => Nested.bool

def Scalar.term : Scalar → Named.Term
  | .int => .atom .int
  | .bool => .atom .bool

structure Signature where
  arg : Scalar
  out : Scalar
  deriving DecidableEq, Repr

def Signature.ty (s : Signature) : Named.Term := .arr s.arg.term s.out.term

def Admits (p : Scc.Program) (ρ : Named.Env) (i : Nat) (s : Signature) :=
  ∃ t, p.Instance i ρ t ∧ Center.Le p.variance t (Named.eval ρ s.ty)

abbrev Functions := List Joint.Function

inductive Uses (fs : Functions) where
  | result (name : Nat)
  | letVal (name : Nat) (rhs : Term) (body : Uses fs)
  | call (name : Nat) (fn : Fin fs.length) (args : Arguments) (body : Uses fs)
  | apply (name fn : Nat) (arg : Term) (body : Uses fs)
  | invoke (name target : Nat) (arg : Term) (body : Uses fs)

structure Block where
  group : Scc.Group
  fns : Functions
  body : Uses fns
  captured : Store := empty

def space : Functions → Nat
  | [] => 0
  | f :: fs => f.erase.count + space fs

variable {fs : Functions}

def Uses.count : Uses fs → Nat
  | .result _ => 0
  | .call _ i _ b => (fs.get i).erase.count + b.count
  | .letVal _ _ b | .apply _ _ _ b | .invoke _ _ _ b => b.count

def Uses.ops : Uses fs → List Defaults.Op
  | .result _ => []
  | .call _ i args b => Defaults.effectsFor (Joint.shape args) (fs.get i).params ++ b.ops
  | .letVal _ _ b | .apply _ _ _ b | .invoke _ _ _ b => b.ops

abbrev Block.count (e : Block) := space e.fns + e.body.count
abbrev Block.size (e : Block) := width e.count

variable {k : Nat} {S : Type}

/-- Check unused definitions as well. -/
def Declarations (Γ : Context k) (m : Graph 0 S) (v : Ref k → S) :
    (fs : Functions) → Slots k (space fs) → Prop
  | [], _ => RegularNestedModels.Realizes (layout (fun _ => .var)) m Structural.rowLe v
  | f :: gs, a => Joint.Declares f Γ (first a) m v ∧ Declarations Γ m v gs (last a)

def Uses.Judges (accept : Nat → Signature → Prop) (Γ : Context k) (tag : Ref k)
    (m : Graph 0 S) (v : Ref k → S) (row : List Nat) (s : Poly.Locals k) :
    (b : Uses fs) → Slots k b.count → Slot k → Prop
  | .result i, _, z => ∃ entry, s i = some entry ∧ entry.slot = z
  | .letVal x rhs b, a, z =>
    ∃ t, rhs.Types (order m v) (Poly.ctx s) t ∧
      b.Judges accept Γ tag m v row (save s x (Poly.plain t)) a z
  | .call x i args b, a, z =>
    ∃ entry, Joint.Invokes (fs.get i) Γ (Poly.ctx s) (first a) tag args m v entry row ∧
      b.Judges accept Γ tag m v row (save s x entry) (last a) z
  | .apply x fn arg b, a, z =>
    ∃ g, s fn = some g ∧ ∃ t, arg.Types (order m v) (Poly.ctx s) t ∧ ∃ next,
      (0 < g.slot.left ∧ Applied g.nodes (order m v) g.slot.ty [t] next.ty ∧
        next.left = g.slot.left - 1) ∧
      b.Judges accept Γ tag m v row (save s x ⟨g.nodes,next⟩) a z
  | .invoke x i arg b, a, z =>
    ∃ sig, accept i sig ∧ ∃ t, arg.Types (order m v) (Poly.ctx s) t ∧
      order m v t sig.arg.ref ∧ b.Judges accept Γ tag m v row (save s x (Poly.plain sig.out.ref)) a z

def Uses.Types (p : Scc.Program) (ρ : Named.Env) (Γ : Context k) (tag : Ref k)
    (m : Graph 0 S) (v : Ref k → S) (row : List Nat) (s : Poly.Locals k) (b : Uses fs) :=
  b.Judges (Admits p ρ) Γ tag m v row s

def Block.Typing (e : Block) (ρ : Named.Env) (z : Ref e.size) (n : Nat)
    (m : Graph 0 S) (v : Ref e.size → S) (row : List Nat) :=
  Declarations (Poly.frozen e.captured) m v e.fns (first (fresh e.count)) ∧
    ∃ plan, Scc.Online.Resolves e.group [] e.group.dots plan ∧
      (e.group.program plan).Valid ρ ∧
      e.body.Types (e.group.program plan) ρ (Poly.frozen e.captured) (token e.count)
        m v row (Poly.initial e.captured) (last (fresh e.count)) ⟨z,n⟩

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
