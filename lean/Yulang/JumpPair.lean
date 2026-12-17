import Std

/-!
# The scalar VM's fused pair

Local addresses in an image are relative to the current frame base.
The image checker permits a second Load to read the just-pushed first
operand. Both reads are pure. No stability hypothesis on the second
address is needed. A cell and a local belong to different arrays.

The binary operation is arbitrary and receives its inputs in order.
Its result type can include failures. As in the VM, the caller does
not inspect temporary slots after a fault. Address arithmetic below is
in naturals; successful machine addresses must fit in usize.
-/
namespace Yulang.Jump

inductive Source (α : Type) where
  | cell (i : Nat)
  | local (i : Nat)
  | literal (x : α)
  deriving Repr, DecidableEq

variable {α β : Type} (cells stack : Array α) (base : Nat)

def read : Source α → Option α
  | .cell i => cells[i]?
  | .local i => stack[base + i]?
  | .literal x => some x

/-- Read the old stack first. Only the failed lookup needs to check
whether the virtual last element supplies the requested operand. -/
def after (x : α) : Source α → Option α
  | .local i =>
    match stack[base + i]? with
    | some v => some v
    | none => if base + i = stack.size then some x else none
  | src => read cells stack base src

theorem after_eq (x : α) (src : Source α) :
    after cells stack base x src = read cells (stack.push x) base src := by
  cases src with
  | cell | literal => rfl
  | «local» i =>
    rw [after,read,Array.getElem?_push]
    by_cases eq : base + i = stack.size
    · simp [eq]
    simp only [eq,↓reduceIte]
    cases stack[base+i]? <;> rfl

def load (src : Source α) : Option (Array α) := do
  let x ← read cells stack base src
  return stack.push x

/-- Original binary command. Underflow and invalid reads fail. -/
def executeOp (vs : Array α) (op : α → α → β) : Option (Array α × β) := do
  let y ← vs.back?
  let x ← vs.pop.back?
  return (vs.pop.pop,op x y)

def separate (left right : Source α) (op : α → α → β) : Option (Array α × β) := do
  let s ← load cells stack base left
  let t ← load cells s base right
  executeOp t op

def pair (left right : Source α) (op : α → α → β) : Option (Array α × β) := do
  let x ← read cells stack base left
  let y ← after cells stack base x right
  return (stack,op x y)

theorem pair_eq (left right : Source α) (op : α → α → β) :
    pair cells stack base left right op = separate cells stack base left right op := by
  unfold pair separate load
  cases read cells stack base left with
  | none => rfl
  | some x =>
    simp [after_eq]
    cases read cells (stack.push x) base right with
    | none => rfl
    | some y => simp [executeOp]

/-- The initializer shortcut uses one implicit false argument. -/
theorem initializer_eq (argument : α) (left right : Source α) (op : α → α → β) :
    pair cells #[argument] 0 left right op = separate cells #[argument] 0 left right op :=
  pair_eq ..

example : pair #[] #[0] 0 (.literal 7) (.local 1) Nat.add = some (#[0],14) := by decide +kernel
example : pair #[] #[0] 0 (.literal 7) (.local 2) Nat.add = none := by decide +kernel

end Yulang.Jump
