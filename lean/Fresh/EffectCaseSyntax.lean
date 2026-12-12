import Fresh.EffectCaseData

/-! Resolved syntax, with no types, rows, or proof arguments on
    subexpressions. Operation and value arms retain source order within
    their respective tables. A return and a request are disjoint. -/
namespace Fresh.Effect.Branch

mutual
  inductive Term (n : Nat) where
    | lit (x : Value)
    | var (index : Nat)
    | bind (x y : Term n)
    | tagged (name : String) (x : Term n)
    | isZero (x : Term n)
    | send (o : Mark n) (payload : Bool)
    | resume (index reply : Nat)
    | resumeVar (slot index : Nat)
    | casesOf (x : Term n) (arms : ValueArms n)
    | handle (x : Term n) (z : Zone n) (mask : Permission)
        (operations : OpArms n) (values : ValueArms n)

  inductive ValueArms (n : Nat) where
    | nil
    | cons (pat : Pat) (body : Term n) (guard : Option (Term n)) (tail : ValueArms n)

  inductive OpArms (n : Nat) where
    | nil
    | cons (key : Key) (literal : Option Bool) (body : Term n)
        (guard : Option (Term n)) (tail : OpArms n)
end

variable {n : Nat}

def handler (z : Zone n) (mask : Permission) (ops : Ops n) (values : Cases n) : Handler n :=
  ⟨z,mask,ops,match values with | [] => none | xs => some xs⟩

mutual
  def Term.compile : Term n → Code n
    | .lit x => .lit x
    | .var i => .var i
    | .bind x y => .bind x.compile y.compile
    | .tagged name x => .tagged name x.compile
    | .isZero x => .isZero x.compile
    | .send o b => .send o b
    | .resume i y => .resume i y
    | .resumeVar i j => .resumeVar i j
    | .casesOf x arms => .casesOf x.compile arms.compile
    | .handle x z mask ops vals => .catchWith x.compile (handler z mask ops.compile vals.compile)

  def ValueArms.compile : ValueArms n → Cases n
    | .nil => []
    | .cons p b none tail => ⟨p,b.compile,none⟩ :: tail.compile
    | .cons p b (some g) tail => ⟨p,b.compile,some g.compile⟩ :: tail.compile

  def OpArms.compile : OpArms n → Ops n
    | .nil => []
    | .cons k l b none tail => ⟨k,l,b.compile,none⟩ :: tail.compile
    | .cons k l b (some g) tail => ⟨k,l,b.compile,some g.compile⟩ :: tail.compile
end

namespace Term
variable (x : Term n)

def infer := x.compile.infer
def run := x.compile.run
def Typing := x.compile.Typing

theorem exact (Γ s) : x.infer Γ = some s ↔ x.Typing Γ s := x.compile.exact Γ s

theorem rejects (Γ) : x.infer Γ = none ↔ ¬ ∃ s, x.Typing Γ s := x.compile.rejected Γ

theorem safety {Γ s σ} (ty : x.Typing Γ s) (ok : Valid Γ σ) : s.OK (x.run σ) :=
  x.compile.safe ty ok

theorem closed {s} (ok : x.infer {} = some s) : s.OK (x.run {}) :=
  x.compile.closed_safe ok

theorem returns {s} (ok : x.infer {} = some s) (pure : s.row = []) :
    ∃ v, x.run {} = .ret (some v) ∧ point v ∈ s.vals :=
  x.compile.closed ok pure

end Term
end Fresh.Effect.Branch
