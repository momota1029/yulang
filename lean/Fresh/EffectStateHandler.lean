import Fresh.EffectCellSolver

/-! Two total arms under one recursive binder. Each body has the form
    let ... in loop next (k reply). The three inputs are resolved names,
    not tags indicating which operation is a read or a write. -/
namespace Fresh.Effect

inductive InputValue where
  | current | payload | unit
  deriving DecidableEq, Repr

def InputValue.eval (old x u : Nat) : InputValue → Nat
  | .current => old
  | .payload => x
  | .unit => u

inductive Argument : Nat → Type where
  | input (a : InputValue) : Argument n
  | localVar (i : Fin n) : Argument n
  | bind (x : Argument n) (body : Argument (n+1)) : Argument n

namespace Argument

def eval {α : Type} (f : InputValue → α) {n} : Argument n → (Fin n → α) → α
  | .input a, _ => f a
  | .localVar i, σ => σ i
  | .bind x body, σ => body.eval f (Fin.cases (x.eval f σ) σ)

theorem symbolic {n} (e : Argument n) (σ : Fin n → InputValue) (f : InputValue → Nat) :
    e.eval f (f ∘ σ) = f (e.eval id σ) := by
  induction e with
  | input | localVar => rfl
  | bind x body left right =>
    rw [eval,eval,left,← right]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl

end Argument

structure LoopArm where
  key : Key
  next : Argument 0
  reply : Argument 0

namespace LoopArm

def step (a : LoopArm) (old x u : Nat) : Nat × Nat :=
  let f := InputValue.eval old x u
  (a.next.eval f Fin.elim0, a.reply.eval f Fin.elim0)

def flow (a : LoopArm) : InputValue × InputValue :=
  (a.next.eval id Fin.elim0, a.reply.eval id Fin.elim0)

theorem flow_exact (a : LoopArm) (i j : InputValue) :
    a.flow = (i,j) ↔ ∀ old x u, a.step old x u = (i.eval old x u,j.eval old x u) := by
  have eq (old x u) :
      a.step old x u = (a.flow.1.eval old x u,a.flow.2.eval old x u) := by
    let f := InputValue.eval old x u
    have none : (Fin.elim0 : Fin 0 → Nat) = f ∘ Fin.elim0 := funext fun i => Fin.elim0 i
    rw [step,none,Argument.symbolic,Argument.symbolic]
    rfl
  constructor
  · intro h old x u; rw [eq,h]
  · intro h
    have distinct {l r : InputValue} (e : l.eval 0 1 2 = r.eval 0 1 2) : l = r := by
      cases l <;> cases r <;> first | rfl | contradiction
    have both := (eq 0 1 2).symm.trans (h 0 1 2)
    exact Prod.ext (distinct (congrArg Prod.fst both)) (distinct (congrArg Prod.snd both))

end LoopArm

structure StateHandler where
  first : LoopArm
  second : LoopArm

namespace StateHandler

/-- Unary state parameter. The operation numbers come from the two
    recursive calls, in either declaration order. -/
def ordered (w r : LoopArm) : Option Cell :=
  if h : w.key.parent = r.key.parent ∧ w.key.op ≠ r.key.op ∧
      w.flow = (.payload,.unit) ∧ r.flow = (.current,.current) then
    some ⟨w.key.parent,w.key.op,r.key.op,h.2.1,0⟩
  else none

def infer (h : StateHandler) : Option Cell :=
  (ordered h.first h.second).or (ordered h.second h.first)

/-- Independent specification, quantified over all incoming values. -/
def Implements (w r : LoopArm) (s : Cell) :=
  s.index = 0 ∧ w.key = s.write ∧ r.key = s.read ∧
    (∀ old x u, w.step old x u = (x,u)) ∧
    (∀ old x u, r.step old x u = (old,old))

private theorem ordered_exact (w r : LoopArm) (s : Cell) :
    ordered w r = some s ↔ Implements w r s := by
  unfold ordered Implements
  split
  · rename_i ok
    constructor
    · rintro ⟨⟩
      exact ⟨rfl,rfl,by simp only [Cell.read,ok.1],
        (w.flow_exact _ _).mp ok.2.2.1,(r.flow_exact _ _).mp ok.2.2.2⟩
    · rintro ⟨idx,hw,hr,_⟩
      cases s
      simp only [hw,hr,Cell.write,Cell.read] at *
      subst_vars
      rfl
  · rename_i no
    refine iff_of_false (by simp) ?_
    rintro ⟨_,hw,hr,writes,reads⟩
    exact no ⟨by rw [hw,hr]; rfl,by rw [hw,hr]; exact s.distinct,
      (w.flow_exact _ _).mpr writes,(r.flow_exact _ _).mpr reads⟩

theorem infer_exact (h : StateHandler) (s : Cell) :
    h.infer = some s ↔ Implements h.first h.second s ∨ Implements h.second h.first s := by
  rw [infer,← ordered_exact,← ordered_exact]
  cases eq : ordered h.first h.second with
  | none => simp [Option.or]
  | some t =>
    have f := (ordered_exact _ _ _).mp eq
    have no : ordered h.second h.first ≠ some s := by
      intro e
      have g := (ordered_exact _ _ _).mp e
      have bad := (f.2.2.2.1 0 1 2).symm.trans (g.2.2.2.2 0 1 2)
      contradiction
    simp only [Option.or,no,or_false]

end StateHandler
end Fresh.Effect
