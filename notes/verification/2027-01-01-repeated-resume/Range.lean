import Std

/-! A local handler runs to a scalar exit for each item. Its fresh serial
    and guard identifiers do not escape. The row has no other effects and
    restores the caller's depth. The uniformity hypothesis below is for the
    entire range, not inferred by sampling its endpoints. -/
namespace LocalRange

structure Row where
  answer : Int
  guards : Nat
  need : Nat

structure State where
  acc : Int
  serial : Nat
  activation : Nat

def signed (sub : Bool) (x : Int) := if sub then -x else x

def advance (s : State) (change : Int) (rows guards : Nat) : State :=
  ⟨s.acc + change, s.serial + rows, s.activation + rows * guards⟩

def run (row : Int → Row) (first : Int) (s : State) (sub : Bool) (depth : Nat) :
    Nat → Option State
  | 0 => some s
  | m+1 => (run row first s sub depth m).bind fun t =>
      let r := row (first + m)
      if r.need ≤ depth then some (advance t (signed sub r.answer) 1 r.guards) else none

def total (a d : Int) : Nat → Int
  | 0 => 0
  | m+1 => total a d m + (a + m*d)

theorem endpoints (a d : Int) (n : Nat) :
    2 * total a d (n+1) = ((n : Int)+1) * (a + (a + n*d)) := by
  induction n with
  | zero => simp [total]; omega
  | succ n ih =>
    rw [total, Int.mul_add, ih]
    simp only [Int.natCast_succ]
    grind

/-- The bounds used to check every prefix, even if the sign changes. -/
theorem prefixes (a d seed : Int) (n m : Nat) (h : m ≤ n+1) :
    let lo := min 0 (min a (a + n*d))
    let hi := max 0 (max a (a + n*d))
    seed + ((n : Int)+1)*lo ≤ seed + total a d m ∧
    seed + total a d m ≤ seed + ((n : Int)+1)*hi := by
  let lo := min 0 (min a (a + n*d))
  let hi := max 0 (max a (a + n*d))
  have part : m*lo ≤ total a d m ∧ total a d m ≤ m*hi := by
    induction m with
    | zero => simp [total]
    | succ i ih =>
      have prev := ih (by omega)
      have item : lo ≤ a + i*d ∧ a + i*d ≤ hi := by
        have le : (i : Int) ≤ n := by omega
        unfold lo hi
        by_cases pos : 0 ≤ d
        · have := Int.mul_le_mul_of_nonneg_right le pos
          have := Int.mul_nonneg (Int.natCast_nonneg i) pos
          omega
        · have neg : 0 ≤ -d := by omega
          have p := Int.mul_le_mul_of_nonneg_right le neg
          have q := Int.mul_nonneg (Int.natCast_nonneg i) neg
          simp only [Int.mul_neg] at p q
          omega
      rw [total, Int.natCast_succ, Int.add_mul, Int.add_mul]
      omega
  have le : (m : Int) ≤ (n : Int)+1 := by omega
  have low := Int.mul_le_mul_of_nonneg_right le (show 0 ≤ -lo by unfold lo; omega)
  have high := Int.mul_le_mul_of_nonneg_right le (show 0 ≤ hi by unfold hi; omega)
  simp only [Int.mul_neg] at low
  change seed + ((n : Int)+1)*lo ≤ _ ∧ _ ≤ seed + ((n : Int)+1)*hi
  omega

/-- n is the last offset, so the fold has n+1 items. Only one depth
    comparison and two signed endpoint values are needed. -/
theorem aggregate (row : Int → Row) (first a d : Int) (s : State) (sub : Bool)
    (n g need depth : Nat)
    (uniform : ∀ i : Nat, i ≤ n → row (first + i) = ⟨a + i*d, g, need⟩) :
    run row first s sub depth (n+1) =
      if need ≤ depth then
        some (advance s ((((n : Int)+1) * (signed sub a + signed sub (a + n*d))) / 2)
          (n+1) g)
      else none := by
  have sign (i : Nat) : signed sub (a + i*d) = signed sub a + i * signed sub d := by
    cases sub <;> simp [signed, Int.mul_neg, Int.neg_add]
  by_cases fits : need ≤ depth
  · have part (m : Nat) (h : m ≤ n+1) :
        run row first s sub depth m =
          some (advance s (total (signed sub a) (signed sub d) m) m g) := by
      induction m with
      | zero => simp [run, total, advance]
      | succ i ih =>
        rw [run, ih (by omega)]
        simp [uniform i (by omega), fits, advance, sign, total, Nat.succ_mul,
          Nat.add_assoc, Int.add_assoc]
    rw [ite_eq_left fits, part _ (by omega), sign, ← endpoints]
    rw [show ∀ x : Int, 2*x / 2 = x by intro x; omega]
  · rw [ite_eq_right fits, run]
    cases run row first s sub depth n <;> simp [uniform n (by omega), fits]

#print axioms endpoints
#print axioms prefixes
#print axioms aggregate

def slope (row : Int → Row) (lo hi : Int) :=
  if lo = hi then 0 else ((row hi).answer - (row lo).answer) / (hi - lo)

def issue (counts : Nat × Nat) (r : Row) : Nat × Nat :=
  (counts.1 + 1, counts.2 + r.guards)

/-- Reconstruct the rows in source order. Equal or repeated inputs still
    allocate distinct identifiers. The interval may be a singleton. -/
theorem replay (row : Int → Row) (lo hi a d : Int) (g need serial activation : Nat)
    (xs : List Int) (ordered : lo ≤ hi)
    (uniform : ∀ x, lo ≤ x → x ≤ hi → row x = ⟨a + (x-lo)*d, g, need⟩)
    (inside : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) :
    slope row lo hi = (if lo = hi then 0 else d) ∧
    xs.map row = xs.map (fun x => ⟨(row lo).answer + (x-lo)*slope row lo hi, g, need⟩) ∧
    (xs.map row).foldl issue (serial, activation) =
      (serial + xs.length, activation + xs.length*g) := by
  have left : (row lo).answer = a := by simp [uniform lo (by omega) ordered]
  have exactSlope : slope row lo hi = (if lo = hi then 0 else d) := by
    unfold slope
    split
    · rfl
    · rw [left, uniform hi ordered (by omega)]
      rw [show ∀ z : Int, a + z - a = z by intro z; omega]
      exact Int.mul_ediv_cancel_left d (by omega)
  refine ⟨exactSlope, List.map_congr_left ?_, ?_⟩
  · intro x hx
    obtain ⟨l, h⟩ := inside x hx
    rw [uniform x l h, left, exactSlope]
    split
    · simp [show x = lo by omega]
    · rfl
  · induction xs generalizing serial activation with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨l, h⟩ := inside x (by simp)
      simp only [List.map_cons, List.foldl_cons, uniform x l h, issue]
      rw [ih _ _ (fun y hy => inside y (by simp [hy]))]
      simp only [List.length_cons, Nat.succ_mul]
      congr 1 <;> omega

#print axioms replay
end LocalRange

namespace LocalRange

/-- The right segment sees the accumulator and both counters left by
    the first. Either segment may fail its own depth check. -/
theorem splitRun (row : Int → Row) (first : Int) (s : State) (sub : Bool)
    (depth left right : Nat) :
    run row first s sub depth (left + right) =
      (run row first s sub depth left).bind fun t =>
        run row (first + left) t sub depth right := by
  induction right with
  | zero => cases run row first s sub depth left <;> rfl
  | succ right ih =>
    rw [Nat.add_succ, run, ih, Int.natCast_add, ← Int.add_assoc]
    cases run row first s sub depth left <;> rfl

/-- The split is the first input in the second segment, clipped to the
    range. Equality is on the left for x > b and on the right for x < b. -/
def cut (first b : Int) (len : Nat) (gt : Bool) :=
  min len (((if gt then b+1 else b) - first).toNat)

theorem boundary (first b : Int) (len : Nat) (gt : Bool) :
    let k := cut first b len gt
    k + (len-k) = len ∧
    (∀ i : Nat, i < k → if gt then first + i ≤ b else first + i < b) ∧
    (∀ j : Nat, j < len-k → if gt then first + k + j > b else first + k + j ≥ b) := by
  cases gt <;> simp only [cut, Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨by omega, fun _ _ => by omega, fun _ _ => by omega⟩

/-- Each nonempty segment has its own affine formula, budget and grants. -/
theorem twoSegments (row : Int → Row) (first a d b e : Int) (s : State) (sub : Bool)
    (depth n m g h p q : Nat)
    (left : ∀ i : Nat, i ≤ n → row (first + i) = ⟨a + i*d, g, p⟩)
    (right : ∀ j : Nat, j ≤ m → row (first + ↑(n+1 : Nat) + j) = ⟨b + j*e, h, q⟩) :
    run row first s sub depth ((n+1) + (m+1)) =
      if p ≤ depth ∧ q ≤ depth then
        let t := advance s (((n+1 : Int) * (signed sub a + signed sub (a + n*d))) / 2) (n+1) g
        some (advance t (((m+1 : Int) * (signed sub b + signed sub (b + m*e))) / 2) (m+1) h)
      else none := by
  rw [splitRun, aggregate row first a d s sub n g p depth left]
  by_cases fits : p ≤ depth
  · simp only [fits, true_and, ↓reduceIte, Option.bind_some]
    exact aggregate row _ b e _ sub m h q depth right
  · simp [fits]

#print axioms splitRun
#print axioms boundary
#print axioms twoSegments
end LocalRange
