import Yulang.Binary64Word

/-!
# The complete conversion plan used by the Rust emitter

The test tree depends on lengths only. A terminal selects one pair of
operands (or no division at all), not a second rounding algorithm.
`exact` quantifies over unreduced fractions as well as integer inputs.
-/
namespace Yulang.Binary64Bands.Plan

open Binary64Rounding

inductive Path where
  | zero | overflow | whole | narrow | up | down
  deriving DecidableEq,Repr

inductive Test where
  | empty | huge | one | short | left
  deriving DecidableEq,Repr

structure Lengths where
  pb : Nat
  db : Nat
  s : Nat

def lengths (p d : Nat) : Lengths := ⟨bits p,bits d,clipped (bits p) (bits d)⟩

def Test.holds (a : Lengths) : Test → Bool
  | .empty => a.pb == 0
  | .huge => 2046 ≤ a.s
  | .one => a.db == 1
  | .short => decide (a.pb ≤ 64 ∧ a.db ≤ 64)
  | .left => a.s ≤ 1075

inductive Tree where
  | ret (k : Path)
  | branch (t : Test) (yes no : Tree)

def Tree.run (a : Lengths) : Tree → Path
  | .ret k => k
  | .branch t yes no => if t.holds a then yes.run a else no.run a

def plan : Tree :=
  .branch .empty (.ret .zero) <|
  .branch .huge (.ret .overflow) <|
  .branch .one (.ret .whole) <|
  .branch .short (.ret .narrow) <|
  .branch .left (.ret .up) (.ret .down)

def Path.run (p d : Nat) (a : Lengths) : Path → Nat
  | .zero => 0
  | .overflow => finiteLimit
  | .whole => pick a.s (significant p a.pb)
  | .narrow => pick a.s (divide (p <<< (1075-a.s)) (d <<< (a.s-1075)))
  | .up => pick a.s (divide (p <<< (1075-a.s)) d)
  | .down => pick a.s (divide p (d <<< (a.s-1075)))

def run (p d : Nat) :=
  let a := lengths p d
  (plan.run a).run p d a

def word (negative : Bool) (p d : Nat) :=
  (if negative then 2^63 else 0) + run p d

theorem one {d : Nat} (hd : 0 < d) : bits d = 1 ↔ d = 1 := by
  constructor
  · intro h
    have := fits_bits d
    rw [h] at this
    omega
  · rintro rfl; rfl

theorem narrow_eq (p d s : Nat) :
    divide (p <<< (1075-s)) (d <<< (s-1075)) = quotient p d s := by
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,quotient]
  split
  · simp [Nat.sub_eq_zero_of_le (show s ≤ 1075 by omega)]
  · simp [Nat.sub_eq_zero_of_le (show 1075 ≤ s by omega)]

theorem run_eq (p d : Nat) (hd : 0 < d) : run p d = unsigned p d := by
  by_cases h : p = 0
  · subst p
    rfl
  have hp := Nat.pos_of_ne_zero h
  have nz : bits p ≠ 0 := by simp [bits,h]
  simp only [run,plan,Tree.run,Test.holds,lengths,beq_iff_eq,decide_eq_true_eq,nz,
    ↓reduceIte,clipped_eq hp hd, unsigned,h]
  by_cases hf : 2046 ≤ shift p d
  · rw [ite_eq_left (show 2046 ≤ min (shift p d) 2046 by omega),ite_eq_left hf]
    rfl
  rw [Nat.min_eq_left (by omega),ite_eq_right hf,ite_eq_right hf]
  split
  · have := (one hd).mp ‹_›
    subst d
    rw [Path.run,integer_eq hp]
  split
  · rw [Path.run,narrow_eq]
  split <;> simp [Path.run,quotient,Nat.shiftLeft_eq, *]

theorem exact (negative : Bool) (p d : Nat) (hd : 0 < d) :
    word negative p d =
      (Binary64.toWord (Fresh.Number.binary64 negative (units p) d hd)).val := by
  rw [word,run_eq _ _ hd]
  exact encode_eq _ _ _ hd

def divisions : Path → Nat
  | .zero | .overflow | .whole => 0
  | .narrow | .up | .down => 1

theorem at_most_one (p d : Nat) : divisions (plan.run (lengths p d)) ≤ 1 := by
  cases plan.run (lengths p d) <;> decide

theorem no_division (p : Nat) : divisions (plan.run (lengths p 1)) = 0 := by
  unfold plan
  simp only [Tree.run,Test.holds,lengths,show bits 1 = 1 by rfl,beq_self_eq_true,↓reduceIte]
  repeat
    first | rfl | split

theorem finite_or_infinity (p d : Nat) (hd : 0 < d) : run p d ≤ finiteLimit := by
  rw [run_eq _ _ hd,unsigned]
  split
  · simp
  dsimp only
  split
  · exact Nat.le_refl _
  unfold pick
  split <;> apply Nat.min_le_left

theorem fits_output (negative : Bool) (p d : Nat) (hd : 0 < d) :
    word negative p d < 2^64 := signed_word negative (finite_or_infinity _ _ hd)

/-- Only the last two paths require a multi-limb division. -/
theorem multi_limb {p d : Nat} (h : plan.run (lengths p d) = .up ∨
    plan.run (lengths p d) = .down) :
    64 < bits p ∨ 64 < bits d := by
  by_cases small : bits p ≤ 64 ∧ bits d ≤ 64
  · simp only [plan,Tree.run,Test.holds,lengths,decide_eq_true_eq,small] at h
    repeat
      first | contradiction | split at h | simp at h
  · omega

end Yulang.Binary64Bands.Plan
