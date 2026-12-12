import Fresh.EffectFromScope

/-! A sequence of resolved bindings after a record-pattern call.
    `call x f a b` binds the result of applying f to a once, then runs b.
    A function can be used more than once. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source

inductive Steps where
  | result (name : Nat)
  | letVal (name : Nat) (rhs : Term) (body : Steps)
  | call (name fn : Nat) (arg : Term) (body : Steps)

namespace Steps
variable {k : Nat}

def run (e : Frame) : Steps → Option Returned
  | .result i => e i
  | .letVal x rhs b => do
    let v ← rhs.run (store e)
    b.run (save e x (.scalar v))
  | .call x f arg b => do
    let r ← e f
    let v ← arg.run (store e)
    let next ← r.apply v
    b.run (save e x next)

def generate (ns : Nodes 0 k) (s : Scope k) : Steps → Build k (Slot k)
  | .result i => Build.read (s i)
  | .letVal x rhs b =>
    Build.bind (rhs.generate (scalars s)) fun t => b.generate ns (save s x ⟨t,0⟩)
  | .call x f arg b =>
    Build.bind (Build.read (s f)) fun fn =>
    Build.bind (arg.generate (scalars s)) fun t =>
    Build.bind (fn.call ns t) fun next => b.generate ns (save s x next)

def Types (ns : Nodes 0 k) (le : Order k) (s : Scope k) : Steps → Slot k → Prop
  | .result i, z => s i = some z
  | .letVal x rhs b, z => ∃ t, rhs.Types le (scalars s) t ∧ b.Types ns le (save s x ⟨t,0⟩) z
  | .call x f arg b, z =>
    ∃ fn, s f = some fn ∧ ∃ t, arg.Types le (scalars s) t ∧ ∃ next,
      (0 < fn.left ∧ Applied ns le fn.ty [t] next.ty ∧ next.left = fn.left - 1) ∧
        b.Types ns le (save s x next) z

theorem exact (b : Steps) (ns : Nodes 0 k) (le : Order k) (s z) :
    Build.Yields le (b.generate ns s) z ↔ b.Types ns le s z := by
  induction b generalizing s with
  | result => exact Build.read_iff ..
  | letVal _ _ _ ih => simp only [generate,Types,Build.bind_iff,Term.exact,ih]
  | call _ _ _ _ ih =>
    simp only [generate,Types,Build.bind_iff,Build.read_iff,Term.exact,Slot.call_exact,ih]

theorem safe {le : Order k} (ok : Proper le) {ns s e z} {b : Steps}
    (ctx : Aligned ns le s e) (h : b.Types ns le s z) :
    ∃ r, b.run e = some r ∧ Returned.Typed ns le z r := by
  induction b generalizing s e with
  | result i => exact ctx i z h
  | letVal x rhs b ih =>
    obtain ⟨t,typed,body⟩ := h
    obtain ⟨v,eq,mem⟩ := rhs.safe ok (scalars_valid ctx) typed
    rw [run,eq]
    exact ih (save_aligned (r := .scalar v) ctx ⟨rfl,mem⟩) body
  | call x f arg b ih =>
    obtain ⟨fn,found,t,typed,⟨z',n⟩,⟨left,app,eq⟩,body⟩ := h
    change n = _ at eq
    subst n
    obtain ⟨r,get,member⟩ := ctx _ _ found
    obtain ⟨v,argEq,mem⟩ := arg.safe ok (scalars_valid ctx) typed
    obtain ⟨next,applied,nextTy⟩ := member.resume ok left app mem
    simp only [run,get,argEq,Option.bind_eq_bind,Option.bind_some,applied]
    exact ih (save_aligned ctx nextTy) body

end Steps
end Fresh.Effect.Branch.Regular.Nested.Args.Source
