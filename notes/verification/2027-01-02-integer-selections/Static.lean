/-! Append to SelectionJoins from 2027-01-02-selection-demand.
    The original image lookup uses a body and a checked UInt32 position.
    Preparation keeps the full position, including in packed images. -/
namespace StaticSelection
open SelectionJoins

abbrev Address := Nat × UInt32

inductive Scalar where
  | num (n : Int)
  | bit (b : Bool)

inductive Kind where
  | minusOne | zero | one | no | yes

def value : Kind → Scalar
  | .minusOne => .num (-1)
  | .zero => .num 0
  | .one => .num 1
  | .no => .bit false
  | .yes => .bit true

def small (n : Int) : Option Kind :=
  if n = -1 then some .minusOne else
  if n = 0 then some .zero else
  if n = 1 then some .one else none

-- The signed conversion used for classification must reject overflow.
-- In particular no large integer congruent to a small one can enter.
def classify (n : Int) : Option Kind :=
  if -2^31 ≤ n ∧ n < 2^31 then small (Int32.ofInt n).toInt else none

theorem classify_exact (n : Int) : classify n = small n := by
  unfold classify
  split
  · next h => rw [Int32.toInt_ofInt_of_le h.1 h.2]
  · next h =>
    have a : n ≠ -1 := by intro e; subst n; exact h (by decide)
    have b : n ≠ 0 := by intro e; subst n; exact h (by decide)
    have c : n ≠ 1 := by intro e; subst n; exact h (by decide)
    simp [small, a, b, c]

-- Only the arms of a two-way conditional enable Boolean constants.
def pick (arm : Bool) : Option Scalar → Option Kind
  | some (.num n) => classify n
  | some (.bit b) => if arm then some (if b then .yes else .no) else none
  | none => none

theorem pick_exact (arm : Bool) (x : Option Scalar) (k : Kind)
    (hit : pick arm x = some k) : x = some (value k) := by
  cases x with
  | none => contradiction
  | some x =>
    cases x with
    | bit b => cases arm <;> cases b <;> simp [pick] at hit <;> cases hit <;> rfl
    | num n =>
      simp only [pick, classify_exact, small] at hit
      split at hit
      · next h => cases hit; rw [h]; rfl
      split at hit
      · next h => cases hit; rw [h]; rfl
      split at hit
      · next h => cases hit; rw [h]; rfl
      contradiction

variable {S K V : Type} (emit : Scalar → V)
    (old : Address → Option Scalar) (arm : Address → Bool)
    (live : Address → S → Option V) (invalid : Bool)

-- old describes the literals seen by the decoder. Other sources, including
-- live captures or text, never yield a kind. Invalidation changes the
-- selected read back to the original lookup without restarting the row.
def read (a : Address) (s : S) : Option V :=
  match pick (arm a) (old a) with
  | none => live a s
  | some k =>
    if invalid then live (a.1, a.2) s else some (emit (value k))

theorem read_exact
    (stable : invalid = false → ∀ a x, old a = some x → ∀ s, live a s = some (emit x)) :
    read emit old arm live invalid = live := by
  funext a s
  unfold read
  split
  · rfl
  · next k hit =>
    cases h : invalid with
    | true => rfl
    | false => exact (stable h a _ (pick_exact _ _ k hit) s).symm

-- The empty list of guards is an unconditional assignment. With one or
-- more guards, only the first matching row or the default is read.
-- Later operands see earlier writes, including when a later read fails.
theorem stores_exact
    (stable : invalid = false → ∀ a x, old a = some x → ∀ s, live a s = some (emit x))
    (test : Nat → S → Option Bool) (write : Nat → V → S → S)
    (first : Nat) (rows : List (Nat × K)) (fallback : K)
    (before : ∀ row ∈ rows, row.1 < first)
    (kept : ∀ i g, first ≤ i → g < first → ∀ v s, test g (write i v s) = test g s)
    (fields : List (K → Address)) (s : S) :
    (let key := choose test fallback s rows
     run write (fun f t => key.bind (fun k => read emit old arm live invalid (f k) t))
       fields first s) =
    run write (fun f t => eval test live t (project rows fallback f)) fields first s := by
  rw [read_exact emit old arm live invalid stable]
  exact (share_exact test live write first rows fallback before kept fields s).symm

#print axioms classify_exact
#print axioms pick_exact
#print axioms read_exact
#print axioms stores_exact
end StaticSelection
