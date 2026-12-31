import Std

/-!
A pair of signed arithmetic progressions, each optionally followed by a
truncating quotient or remainder. A column represents already checked, pure
arithmetic. Recognition of the producer, checks on discarded intermediates,
and the Rust and native implementations are outside this model.
-/
namespace Yulang.PairSeries

inductive Finish where
  | plain
  | quotient (d : Int64)
  | remainder (d : Int64)

def Finish.divisor : Finish → Int64
  | .plain => 1
  | .quotient d | .remainder d => d

structure Column where
  first : Int
  step : Int
  op : Finish

def Column.term (c : Column) (i : Nat) := c.first + c.step * i

-- The same exceptional inputs are excluded for quotient and remainder.
def Column.Safe (c : Column) (x : Int) : Prop :=
  -2 ^ 63 ≤ x ∧ x < 2 ^ 63 ∧ c.op.divisor ≠ 0 ∧
  (c.op.divisor = -1 → x ≠ -2 ^ 63)

def Column.Valid (c : Column) (last : Nat) := c.Safe c.first ∧ c.Safe (c.term last)

theorem safeAt {c : Column} {last i : Nat} (valid : c.Valid last) (hi : i ≤ last) :
    c.Safe (c.term i) := by
  have h := Int.ofNat_le.mpr hi
  have between :
      (c.first ≤ c.term i ∧ c.term i ≤ c.term last) ∨
      (c.term last ≤ c.term i ∧ c.term i ≤ c.first) := by
    cases Int.le_total 0 c.step with
    | inl pos =>
      exact .inl ⟨Int.le_add_of_nonneg_right (Int.mul_nonneg pos (Int.natCast_nonneg i)),
        Int.add_le_add_left (Int.mul_le_mul_of_nonneg_left h pos) _⟩
    | inr neg =>
      refine .inr ⟨Int.add_le_add_left (Int.mul_le_mul_of_nonpos_left neg h) _, ?_⟩
      have u := Int.mul_nonpos_of_nonpos_of_nonneg neg (Int.natCast_nonneg i)
      simpa only [Column.term, Int.add_zero] using Int.add_le_add_left u c.first
  obtain ⟨⟨lo, hi₁, nz, start⟩, lo₂, hi₂, _, stop⟩ := valid
  refine ⟨by omega, by omega, nz, fun hneg => ?_⟩
  have left := start hneg
  have right := stop hneg
  omega

def Column.value (c : Column) (i : Nat) : Int :=
  match c.op with
  | .plain => c.term i
  | .quotient d => (c.term i).tdiv d.toInt
  | .remainder d => (c.term i).tmod d.toInt

def Column.read (c : Column) (i : Nat) : Int64 :=
  let n := Int64.ofInt c.first + Int64.ofInt c.step * Int64.ofInt i
  match c.op with
  | .plain => n
  | .quotient d => n / d
  | .remainder d => n % d

theorem exactAt {c : Column} {last i : Nat} (valid : c.Valid last) (hi : i ≤ last) :
    (c.read i).toInt = c.value i := by
  obtain ⟨lo, upper, _, safe⟩ := safeAt valid hi
  have exactTerm := Int64.toInt_ofInt_of_le lo upper
  unfold Column.read Column.value
  rw [← Int64.ofInt_mul, ← Int64.ofInt_add, show c.first + c.step * i = c.term i from rfl]
  cases op : c.op with
  | plain => exact exactTerm
  | quotient d =>
    by_cases neg : d = -1
    · have notMin : Int64.ofInt (c.term i) ≠ Int64.minValue := by
        intro eq
        rw [eq, Int64.toInt_minValue] at exactTerm
        exact safe (by rw [op]; exact neg) exactTerm.symm
      exact (Int64.toInt_div_of_ne_left _ d notMin).trans (by rw [exactTerm])
    · exact (Int64.toInt_div_of_ne_right _ d neg).trans (by rw [exactTerm])
  | remainder d => exact (Int64.toInt_mod _ d).trans (by rw [exactTerm])

theorem slice {a b : Column} {last offset len : Nat} (i : Nat)
    (ha : a.Valid last) (hb : b.Valid last) (bounds : offset + len ≤ last + 1) :
    let rows := (List.range (last + 1)).map fun j => (a.value j, b.value j)
    ((rows.drop offset).take len)[i]? =
      if i < len then some ((a.read (offset + i)).toInt, (b.read (offset + i)).toInt)
      else none := by
  simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_map]
  split
  · have inside : offset + i ≤ last := by omega
    rw [List.getElem?_range (Nat.lt_succ_of_le inside), exactAt ha inside, exactAt hb inside]
    rfl
  · rfl

-- A narrow owner starts at the original numerator, before any terminal
-- division. Both bounds are inclusive final indices, so the view is nonempty.
def Column.rebase (c : Column) (offset : Nat) : Column :=
  { c with first := (Int64.ofInt c.first + Int64.ofInt c.step * Int64.ofInt offset).toInt }

theorem rebase {c : Column} {last offset windowLast : Nat}
    (valid : c.Valid last) (bounds : offset + windowLast ≤ last) :
    (c.rebase offset).Valid windowLast ∧
    ∀ i ≤ windowLast, (c.rebase offset).read i = c.read (offset + i) := by
  have start := safeAt valid (Nat.le_trans (Nat.le_add_right offset windowLast) bounds)
  have base : (c.rebase offset).first = c.term offset := by
    unfold Column.rebase
    rw [← Int64.ofInt_mul, ← Int64.ofInt_add]
    exact Int64.toInt_ofInt_of_le start.1 start.2.1
  have term (i : Nat) : (c.rebase offset).term i = c.term (offset + i) := by
    simp only [Column.term, base, Int.natCast_add, Int.mul_add, Int.add_assoc]
    rfl
  constructor
  · unfold Column.Valid
    rw [base, term]
    exact ⟨start, safeAt valid bounds⟩
  · intro i _
    simp only [Column.read, ← Int64.ofInt_mul, ← Int64.ofInt_add]
    have same := term i
    unfold Column.term at same
    rw [same]
    rfl

#print axioms safeAt
#print axioms exactAt
#print axioms slice
#print axioms rebase

end Yulang.PairSeries
