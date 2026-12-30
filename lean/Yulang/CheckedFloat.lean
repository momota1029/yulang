import Yulang.RegisterCalls

/-!
# Using a resolved float conversion in a continuation

The instruction has a resolved operand contract. We model integer and
float representations. The conversions must agree on the guarded interval.
Their concrete implementations, the extraction of evidence and the VM's
private state discipline remain separate obligations.
-/
namespace Yulang.CheckedFloat

/-- The native comparison views a wrapping add as an unsigned word. -/
theorem interval (i : Int) (lo : -(2^63) ≤ i) (hi : i < 2^63) :
    (i + 2^53) % (2^64) ≤ 2^54 ↔ -(2^53) ≤ i ∧ i ≤ 2^53 := by
  omega

inductive Operand (B : Type)
  | integer (i : Int)
  | real (bits : B)

variable {B A : Type} (slow fast : Int → B)

def direct : Operand B → B
  | .integer i => slow i
  | .real bits => bits

def checked : Operand B → Option B
  | .integer i => if -(2^53) ≤ i ∧ i ≤ 2^53 then some (fast i) else none
  | .real bits => some bits

def Agrees := ∀ i : Int, -(2^53) ≤ i ∧ i ≤ 2^53 → fast i = slow i

theorem convert (h : Agrees slow fast) (x : Operand B) {b : B}
    (ok : checked fast x = some b) : direct slow x = b := by
  cases x with
  | real u => exact Option.some.inj ok
  | integer i =>
    simp only [checked] at ok
    split at ok
    next fits => exact (h i fits).symm.trans (Option.some.inj ok)
    next => contradiction

/-- On a failed guard resume with the original operand. A continuation can
include the handler, its reply count and the still private state. -/
theorem resume (h : Agrees slow fast) (k : B → A) (x : Operand B) :
    (match checked fast x with
      | some b => k b
      | none => k (direct slow x)) = k (direct slow x) := by
  cases got : checked fast x with
  | none => rfl
  | some b => exact congrArg k (convert slow fast h x got).symm

/-- Mixed binary operations consume the two converted operands in order. -/
theorem pair (h : Agrees slow fast) (op : B → B → A) (x y : Operand B)
    {a b : B} (left : checked fast x = some a) (right : checked fast y = some b) :
    op a b = op (direct slow x) (direct slow y) := by
  rw [convert slow fast h x left, convert slow fast h y right]

end Yulang.CheckedFloat
