import Std

/-! Enumerate set bits of a nonzero word from low to high. Subtracting
one flips precisely the bits up to the least set bit. Its index is
therefore the highest bit in the xor with the predecessor. This gives
an executable trailing-zero count without scanning the word bit by bit. -/
namespace Yulang.UnifiedInference.SccProjection.Sweep.Bitset

def trailing (w : Nat) := (w ^^^ (w - 1)).log2

variable {w : Nat}

private theorem flipped (nz : w ≠ 0) (i : Nat) :
    (w ^^^ (w - 1)).testBit i = true ↔ ∀ j < i, w.testBit j = false := by
  induction i generalizing w with
  | zero =>
    rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero]
    by_cases z : w % 2 = 1
    · simp [z, show (w - 1) % 2 ≠ 1 by omega]
    · simp [z, show (w - 1) % 2 = 1 by omega]
  | succ i ih =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ]
    by_cases low : w.testBit 0 = false
    · have even : w % 2 ≠ 1 := by simpa [Nat.testBit_zero] using low
      rw [show (w - 1) / 2 = w / 2 - 1 by omega, ← Nat.testBit_xor, ih (by omega)]
      constructor
      · intro all j hj
        cases j with
        | zero => exact low
        | succ j => rw [Nat.testBit_succ]; exact all j (by omega)
      · intro all j hj
        rw [← Nat.testBit_succ]
        exact all _ (by omega)
    · have odd : w % 2 = 1 := by simpa [Nat.testBit_zero] using low
      rw [show (w - 1) / 2 = w / 2 by omega]
      exact iff_of_false (by simp) (fun all => low (all 0 (Nat.zero_lt_succ _)))

theorem least (nz : w ≠ 0) :
    w.testBit (trailing w) = true ∧ ∀ j < trailing w, w.testBit j = false := by
  have pos : w ^^^ (w - 1) ≠ 0 := by
    have bit := (flipped nz 0).mpr (by simp)
    intro zero
    simp [zero] at bit
  have lower := (flipped nz (trailing w)).mp (Nat.testBit_log2 pos)
  refine ⟨?_, lower⟩
  by_cases hit : w.testBit (trailing w) = true
  · exact hit
  have outside := (flipped nz (trailing w + 1)).mpr (by
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · exact lower j h
    · simpa using hit)
  unfold trailing at outside
  rw [Nat.testBit_lt_two_pow Nat.lt_log2_self] at outside
  contradiction

/-- The natural implementation agrees with the 64-bit primitive at
every call site. Zero terminates the loop without a call. -/
theorem trailing_eq_ctz (nz : w ≠ 0) (small : w < 2 ^ 64) :
    trailing w = (BitVec.ofNat 64 w).ctz.toNat := by
  obtain ⟨hit, low⟩ := least nz
  have ne : BitVec.ofNat 64 w ≠ 0#64 := by
    intro eq
    have := congrArg BitVec.toNat eq
    simp [Nat.mod_eq_of_lt small, nz] at this
  have first := BitVec.getLsbD_true_ctz_of_ne_zero ne
  rw [BitVec.getLsbD_ofNat, Bool.and_eq_true, decide_eq_true_eq] at first
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun lt => by simpa [first.2] using low _ lt
  · apply Nat.le_of_not_gt
    intro lt
    have h := BitVec.getLsbD_false_of_lt_ctz lt
    rw [BitVec.getLsbD_ofNat] at h
    simp [Nat.lt_trans lt first.1, hit] at h

/-- AND with the predecessor deletes just the emitted bit. -/
theorem clear (nz : w ≠ 0) (i : Nat) :
    (w &&& (w - 1)).testBit i = true ↔ w.testBit i = true ∧ trailing w < i := by
  obtain ⟨hit, low⟩ := least nz
  rw [Nat.testBit_and, Bool.and_eq_true]
  rcases Nat.lt_trichotomy i (trailing w) with lt | rfl | gt
  · simp [low i lt]
  · have flip := (flipped nz _).mpr low
    simp [Nat.testBit_xor, hit] at flip
    simp [flip]
  · have same : (w ^^^ (w - 1)).testBit i ≠ true :=
      fun h => by simpa [hit] using (flipped nz i).mp h _ gt
    rw [Nat.testBit_xor] at same
    cases ha : w.testBit i <;> cases hb : (w - 1).testBit i <;> simp_all

/-- Even an all-ones word is empty after 64 extractions. -/
private def takeBits : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, w =>
    if w = 0 then [] else trailing w :: takeBits k (w &&& (w - 1))

/-- With k iterations left, all remaining bits have index at least
64 − k. Clearing the least bit maintains this invariant. -/
private theorem take_ok (k : Nat) (small : w < 2 ^ 64) (room : ∀ i, w.testBit i → 64 ≤ i + k) :
    (takeBits k w).Pairwise (· < ·) ∧
      ∀ i, i ∈ takeBits k w ↔ i < 64 ∧ w.testBit i := by
  induction k generalizing w with
  | zero =>
    refine ⟨.nil, ?_⟩
    simp only [takeBits, List.not_mem_nil, false_iff]
    exact fun i ⟨lt, hit⟩ => Nat.not_le_of_gt lt (room i hit)
  | succ k ih =>
    by_cases nz : w = 0
    · simp [takeBits, nz, Nat.zero_testBit]
    simp only [takeBits, nz, ↓reduceIte]
    obtain ⟨hit, low⟩ := least nz
    have bound := room _ hit
    have fits : trailing w < 64 := by
      apply Nat.lt_of_not_ge
      intro ge
      have off := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) ge))
      rw [hit] at off
      contradiction
    obtain ⟨order, mem⟩ := ih (w := w &&& (w - 1)) (Nat.lt_of_le_of_lt Nat.and_le_left small) (by
      intro i bit
      have := (clear nz i).mp bit
      omega)
    refine ⟨List.pairwise_cons.mpr ⟨fun j seen =>
      ((clear nz j).mp ((mem j).mp seen).2).2, order⟩, ?_⟩
    intro j
    rw [List.mem_cons, mem, clear nz]
    rcases Nat.lt_trichotomy j (trailing w) with lt | rfl | gt
    · simp [low j lt, Nat.ne_of_lt lt]
    · simp [hit, fits]
    · simp [Nat.ne_of_gt gt, gt]

def bits (w : Nat) := takeBits 64 w

theorem bits_ordered (small : w < 2 ^ 64) : (bits w).Pairwise (· < ·) :=
  (take_ok 64 small (fun _ _ => by omega)).1

theorem mem_bits (small : w < 2 ^ 64) (i : Nat) : i ∈ bits w ↔ i < 64 ∧ w.testBit i :=
  (take_ok 64 small (fun _ _ => by omega)).2 i

/-- Count successful inner iterations independently of the output. -/
private def count : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, w => if w = 0 then 0 else count k (w &&& (w - 1)) + 1

def pops (w : Nat) := count 64 w

theorem pops_eq (w : Nat) : pops w = (bits w).length := by
  suffices ∀ k w, count k w = (takeBits k w).length from this 64 w
  intro k
  induction k with
  | zero => simp [count, takeBits]
  | succ k ih =>
    intro x
    by_cases nz : x = 0 <;> simp [count, takeBits, nz, ih]

/-- Setting a destination bit using the machine shift and OR gives
the same word, including when the destination index is 63 modulo 64. -/
theorem set_step (u : UInt64) (x : Nat) :
    (u ||| (1 <<< UInt64.ofNat (x % 64))).toNat = u.toNat ||| (1 <<< (x % 64)) := by
  have small : x % 64 < 2 ^ 64 := by omega
  have fits : 1 <<< (x % 64) < 2 ^ 64 := by
    rw [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_one, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt small, Nat.mod_mod, Nat.mod_eq_of_lt fits]

/-- A sparse walk keeps the first 64 port marks in a single word.
Comparing the word before and after insertion reports a first visit.
Larger indices are keys of a separate set, never reduced modulo 64. -/
theorem mark_insert (u : UInt64) {i : Nat} (h : i < 64) :
    let v := u ||| (1 <<< UInt64.ofNat i)
    (v ≠ u ↔ u.toNat.testBit i = false) ∧
    ∀ j, v.toNat.testBit j = true ↔ u.toNat.testBit j = true ∨ j = i := by
  let v := u ||| (1 <<< UInt64.ofNat i)
  have step : v.toNat = u.toNat ||| (1 <<< i) := by
    simpa only [Nat.mod_eq_of_lt h] using set_step u i
  have bits (j : Nat) : v.toNat.testBit j = true ↔ u.toNat.testBit j = true ∨ j = i := by
    simp only [step, Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true_iff, decide_eq_true_eq, eq_comm (a := i)]
  refine ⟨⟨fun ne => ?_, fun miss eq => ?_⟩, bits⟩
  · cases hi : u.toNat.testBit i with
    | false => rfl
    | true =>
      apply False.elim
      apply ne
      apply UInt64.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro j
      apply Bool.eq_iff_iff.mpr
      rw [bits]
      exact ⟨fun e => e.elim id (fun e => e.symm ▸ hi), Or.inl⟩
  · have hit : v.toNat.testBit i = true := (bits i).mpr (.inr rfl)
    change v = u at eq
    simp [eq, miss] at hit

private theorem enough (k : Nat) (small : w < 2 ^ 64)
    (room : ∀ i, w.testBit i → 64 ≤ i + k) : takeBits k w = bits w := by
  obtain ⟨order, found⟩ := take_ok k small room
  have full := bits_ordered small
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ a b => False.elim (Nat.lt_asymm a b)) order full
  exact (List.perm_ext_iff_of_nodup (order.imp Nat.ne_of_lt) (full.imp Nat.ne_of_lt)).mpr
    (fun i => (found i).trans (mem_bits small i).symm)

theorem bits_zero : bits 0 = [] := by simp [bits, takeBits]

/-- The 64-step fuel is invisible to a caller. At each nonzero
word emit the machine trailing-zero count and continue at the word
returned by the machine subtraction and AND. -/
theorem bits_step (u : UInt64) (nz : u ≠ 0) :
    bits u.toNat = u.toBitVec.ctz.toNat :: bits (u &&& (u - 1)).toNat := by
  have ne : u.toNat ≠ 0 := fun eq => nz (UInt64.toNat_inj.mp eq)
  have one : 1 ≤ u := by rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega
  have ctz := trailing_eq_ctz ne u.toNat_lt
  rw [← UInt64.toBitVec_ofNat', UInt64.ofNat_toNat] at ctz
  rw [UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ one, UInt64.toNat_one, ← ctz]
  change takeBits (63 + 1) _ = _
  rw [takeBits, enough 63 (Nat.lt_of_le_of_lt Nat.and_le_left u.toNat_lt) (by
    intro i h
    have := ((clear ne i).mp h).2
    omega)]
  simp [ne]

end Yulang.UnifiedInference.SccProjection.Sweep.Bitset
