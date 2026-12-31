import Std

/-!
Integer identities for the range and short column implementations.
They do not assume, or prove, a correspondence to compiled Rust.
-/
namespace Yuami.VMEntry

def count (first stop : Int) (inclusive : Bool) : Int :=
  stop - first + if inclusive then 1 else 0

/-- Signed difference before taking the length, including reversed ranges. -/
theorem countFits {first stop : Int} (inclusive : Bool)
    (lo : -9223372036854775808 ≤ first) (hi : first ≤ 9223372036854775807)
    (lo' : -9223372036854775808 ≤ stop) (hi' : stop ≤ 9223372036854775807) :
    -18446744073709551615 ≤ count first stop inclusive ∧
    count first stop inclusive ≤ 18446744073709551616 := by
  cases inclusive <;> simp [count] <;> omega

/-- A materialized range has exactly the indices accepted by the step test. -/
theorem inBounds (first stop : Int) (inclusive : Bool) (i : Nat) :
    i < (count first stop inclusive).toNat ↔
    first + i < stop ∨ (inclusive = true ∧ first + i = stop) := by
  cases inclusive <;> simp [count] <;> omega

/-- With no upper endpoint the remaining machine window includes MAX. -/
theorem window (first : Int) (i : Nat) :
    i < (9223372036854775807 + 1 - first).toNat ↔
    first + i ≤ (9223372036854775807 : Int) := by
  omega

/-- A source within a column lies strictly before the next write.
The stride is the current block size, even for a short final block. -/
theorem columnBefore {src dst row size : Nat} (prior : src < dst) (live : row < size) :
    src * size + row < dst * size := by
  calc
    _ < src * size + size := Nat.add_lt_add_left live _
    _ = (src + 1) * size := (Nat.succ_mul src size).symm
    _ ≤ dst * size := Nat.mul_le_mul_right size prior

/-- Every actual block fits the capacity computed for one full block. -/
theorem blockSize (columns total done : Nat) :
    columns * min 256 (total - done) ≤ columns * min 256 total := by
  apply Nat.mul_le_mul_left
  omega

/-- Uniforms occupy two words of scratch per element. If the columns
do not fit, only the two uniform buffers stay in the stack allocation. -/
theorem localSize (width words : Nat) (h : width ≤ 256) :
    2 * width + (if words ≤ 512 - 2 * width then words else 0) ≤ 512 := by
  split <;> omega

#print axioms countFits
#print axioms inBounds
#print axioms window
#print axioms columnBefore
#print axioms blockSize
#print axioms localSize

end Yuami.VMEntry
