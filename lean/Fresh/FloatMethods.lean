import Fresh.Primitive

/-! A resolved float method has an ordinary strict call boundary. Source
    arguments here have already been evaluated. The binary64 evaluator
    is a parameter. These results do not assume real arithmetic identities
    or reflexivity of floating-point equality. -/
namespace Fresh.FloatMethods

inductive Unary where
  | sqrt | exp | ln | sin | cos | tan | abs | floor | ceil | round
  deriving DecidableEq

inductive Binary where
  | pow | atan2
  deriving DecidableEq

inductive Op where
  | one (f : Unary)
  | two (f : Binary)

def pi : UInt64 := 0x400921fb54442d18

def inputs : Op → List Base
  | .one _ => [.float]
  | .two _ => [.float, .float]

/-- A primitive receives numbers already widened to binary64. -/
structure Math where
  unary : Unary → UInt64 → UInt64
  binary : Binary → UInt64 → UInt64 → UInt64

def apply (m : Math) : Op → List UInt64 → Option UInt64
  | .one f, [x] => some (m.unary f x)
  | .two f, [x,y] => some (m.binary f x y)
  | _, _ => none

theorem arity (m : Math) (op : Op) (args : List UInt64) :
    (apply m op args).isSome ↔ args.length = (inputs op).length := by
  cases op <;> rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;>
    simp only [apply, inputs, Option.isSome, List.length_cons, List.length_nil, Nat.add_one, Nat.succ.injEq] <;>
    constructor <;> intro h <;> first | rfl | contradiction

variable {α : Type}

/-- The receiver is the first argument. In particular y.atan2 x keeps
    the order y, x, including both signs of zero. -/
inductive Call (α : Type) where
  | one (f : Unary) (receiver : α)
  | two (f : Binary) (receiver argument : α)

def lower : Call α → Op × List α
  | .one f x => (.one f, [x])
  | .two f x y => (.two f, [x,y])

def source (m : Math) (widen : α → UInt64) : Call α → UInt64
  | .one f x => m.unary f (widen x)
  | .two f x y => m.binary f (widen x) (widen y)

theorem dispatch (m : Math) (widen : α → UInt64) (c : Call α) :
    apply m (lower c).1 ((lower c).2.map widen) = some (source m widen c) := by
  cases c <;> rfl

theorem accepts (t : Base) :
    t.below .float ↔ t = .int ∨ t = .rat ∨ t = .float := by
  cases t <;> simp [Base.below]

end Fresh.FloatMethods
