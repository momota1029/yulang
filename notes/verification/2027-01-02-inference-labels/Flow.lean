import Std

/-!
The directed slot-to-slot edges of one private scalar expansion.
Each instruction contributes either no candidate or one Set (from, to).
One Boolean per instruction models the recorded positions. Only a
successful capture can be replayed. The 32-bit model uses testBit on the
packed value. Identifying the actual Rust stream, checking private slots
and implementing the shifts and bit operations are separate obligations.
-/
namespace Yuami.ScalarFlow

abbrev Edge := Nat × Nat
abbrev Step := Option Edge

-- Consume the next required edge at its first matching instruction.
def capture : List Step → List Edge → Option (List Bool)
  | [], [] => some []
  | [], _ :: _ => none
  | none :: ss, es => (capture ss es).map (false :: ·)
  | some _ :: ss, [] => (capture ss []).map (false :: ·)
  | some a :: ss, e :: es =>
      if a = e then (capture ss es).map (true :: ·)
      else (capture ss (e :: es)).map (false :: ·)

-- Read the mask against the relocated code. A selected instruction
-- must be a Set. The two lists must finish together.
def emit : List Step → List Bool → Option (List Edge)
  | [], [] => some []
  | _ :: ss, false :: bs => emit ss bs
  | some a :: ss, true :: bs => (emit ss bs).map (a :: ·)
  | _, _ => none

-- The slot map need not be injective. Comparing edge values only
-- *after* relocation could otherwise select different positions.
theorem replay (slot : Nat → Nat) (ss : List Step) (es : List Edge) (bs : List Bool)
    (ok : capture ss es = some bs) :
    emit (ss.map (Option.map (Prod.map slot slot))) bs =
      some (es.map (Prod.map slot slot)) := by
  induction ss generalizing es bs with
  | nil =>
    cases es <;> simp [capture] at ok
    subst bs
    rfl
  | cons s ss ih =>
    have skip (h : (capture ss es).map (false :: ·) = some bs) :
        emit ((s :: ss).map (Option.map (Prod.map slot slot))) bs =
          some (es.map (Prod.map slot slot)) := by
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih es tail ht
    cases s with
    | none => exact skip ok
    | some a =>
      cases es with
      | nil => exact skip ok
      | cons e es =>
        simp only [capture] at ok
        split at ok
        · subst a
          obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp ok
          simp [emit, ih es tail ht]
        · exact skip ok

theorem capture_length (ss : List Step) (es : List Edge) (bs : List Bool)
    (ok : capture ss es = some bs) : bs.length = ss.length := by
  induction ss generalizing es bs with
  | nil =>
    cases es <;> simp [capture] at ok
    simp [ok]
  | cons s ss ih =>
    cases s <;> cases es <;> simp only [capture] at ok
    all_goals
      try split at ok
    all_goals
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp ok
      simp [ih _ tail ht]

-- Position zero is the low bit. The exact natural value fits in 32 bits
-- when the compiler's instruction bound holds.
def pack : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * pack bs

theorem pack_lt (bs : List Bool) : pack bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [pack, List.length_cons, Nat.pow_succ]
    have := b.toNat_le
    omega

theorem bit (bs : List Bool) (i : Nat) (h : i < bs.length) :
    (pack bs).testBit i = bs[i] := by
  induction bs generalizing i with
  | nil => simp at h
  | cons b bs ih =>
    cases i with
    | zero =>
      rw [Nat.testBit_zero, pack, List.getElem_cons_zero]
      cases b <;> simp
    | succ i =>
      rw [Nat.testBit_succ, pack, List.getElem_cons_succ]
      have : (b.toNat + 2 * pack bs) / 2 = pack bs := by
        have := b.toNat_le
        omega
      rw [this, ih i (by simpa using h)]

def unpack (n : Nat) (w : UInt32) := (List.range n).map w.toNat.testBit

theorem packed_replay (slot : Nat → Nat) (ss : List Step) (es : List Edge) (bs : List Bool)
    (ok : capture ss es = some bs) (bound : ss.length ≤ 32) :
    emit (ss.map (Option.map (Prod.map slot slot))) (unpack ss.length (UInt32.ofNat (pack bs))) =
      some (es.map (Prod.map slot slot)) := by
  have n := capture_length ss es bs ok
  have fits : pack bs < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (pack_lt bs) (Nat.pow_le_pow_right (by decide) (by omega))
  have read : unpack ss.length (UInt32.ofNat (pack bs)) = bs := by
    unfold unpack
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt fits]
    apply List.ext_getElem (by simp [n])
    intro i _ h
    rw [List.getElem_map, List.getElem_range, bit bs i h]
  rw [read, replay slot ss es bs ok]

private def code : List Step := [some (2, 0), none, some (1, 0), some (2, 0), some (2, 0)]

example : capture code [(2, 0), (2, 0)] =
    some [true, false, false, true, false] := by decide +kernel
example : capture code [(0, 2)] = none := by decide +kernel
example : capture [some (1, 0), some (2, 0)] [(2, 0), (1, 0)] = none := by decide +kernel
example : capture code [(1, 0), (1, 0)] = none := by decide +kernel
example : emit [none] [true] = none := by decide +kernel

example : UInt32.ofNat (pack (List.replicate 31 false ++ [true])) = 0x80000000 := by
  decide +kernel

#print axioms replay
#print axioms capture_length
#print axioms pack_lt
#print axioms bit
#print axioms packed_replay

end Yuami.ScalarFlow
