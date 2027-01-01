import Blocks

/-! Consecutive indices. The first block is the inner action, so the
    second block goes on the left of OrderedPowers.join. -/
namespace Shift

/-- Pointwise composition needs only the original one-sided laws.
    No assumption on how the blocks depend on the index is needed. -/
theorem ordered {A : Type} (r : OrderedPowers.Laws A)
    (l h : Int → OrderedPowers.Block A) (n : Nat) (i : Int) (x : A) :
    OrderedPowers.act r (OrderedPowers.join r (h (i+n)) (l i)) x =
      OrderedPowers.act r (h (i+n)) (OrderedPowers.act r (l i) x) :=
  OrderedPowers.compose r _ _ _

/-! There is no assumption here that the function of the index has a
    compact representation. A new block can always denote the composition,
    but evaluating its two operands independently would still cost work. -/
namespace Indexed
open OrderedPowers

variable {A : Type} (r : Laws A)

def run (row : Int → Block A) (i : Int) (x : A) : Nat → A
  | 0 => x
  | k+1 => act r (row (i+k)) (run row i x k)

theorem split (row : Int → Block A) (i : Int) (x : A) (m n : Nat) :
    run r row i x (m+n) = run r row (i+m) (run r row i x m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change run r row i x ((m+n)+1) = _
    rw [run, run, ih, Int.natCast_add, Int.add_assoc]

structure Span (A : Type) where
  count : Nat
  block : Int → Block A

def follows (l h : Span A) : Span A :=
  ⟨l.count+h.count, fun i => join r (h.block (i+l.count)) (l.block i)⟩

def Valid (row : Int → Block A) (s : Span A) :=
  ∀ i x, act r (s.block i) x = run r row i x s.count

theorem single (row : Int → Block A) : Valid r row ⟨1,row⟩ := by
  intro i x
  simp [run]

theorem pair {row : Int → Block A} {l h : Span A}
    (a : Valid r row l) (b : Valid r row h) : Valid r row (follows r l h) := by
  intro i x
  simp only [follows, Shift.ordered, a i x, b (i+l.count), split r row i x l.count h.count]

def build (one acc : Span A) : List Bool → Span A
  | [] => acc
  | b::bs =>
    let twice := follows r acc acc
    build one (if b then follows r twice one else twice) bs

theorem scan (row : Int → Block A) (bits : List Bool) (s : Span A) (h : Valid r row s) :
    let out := build r ⟨1,row⟩ s bits
    out.count = value s.count bits ∧ Valid r row out := by
  induction bits generalizing s with
  | nil => exact ⟨rfl,h⟩
  | cons bit tail ih =>
    cases bit
    · exact ih _ (pair r h h)
    · exact ih _ (pair r (pair r h h) (single r row))

theorem fold (row : Int → Block A) (bits : List Bool) (i : Int) (x : A) :
    act r ((build r ⟨1,row⟩ ⟨1,row⟩ bits).block i) x = run r row i x (value 1 bits) := by
  obtain ⟨size, ok⟩ := scan r row bits _ (single r row)
  exact (ok i x).trans (congrArg (run r row i x) size)

#print axioms split
#print axioms single
#print axioms pair
#print axioms scan
#print axioms fold
end Indexed

def integers : OrderedPowers.Laws Int :=
  ⟨Int.add, Int.mul, Int.add_assoc, Int.mul_assoc, Int.mul_add⟩

structure Block where
  n : Nat
  p : Int
  s : Int
  d : Int

def point (l : Block) (i : Int) : OrderedPowers.Block Int := ⟨l.p, l.s + l.d*i⟩

def act (l : Block) (i x : Int) : Int := l.s + l.d*i + l.p*x

def join (l h : Block) : Block :=
  ⟨l.n+h.n, h.p*l.p, h.s + h.d*l.n + h.p*l.s, h.d + h.p*l.d⟩

/-- The four-field representation uses integer arithmetic to collect
    terms after substituting the shifted index. -/
theorem collect (l h : Block) (i : Int) :
    point (join l h) i = OrderedPowers.join integers (point h (i+l.n)) (point l i) := by
  simp only [point, join, OrderedPowers.join, integers]
  congr 1 <;> grind

theorem compose (l h : Block) (i x : Int) :
    act (join l h) i x = act h (i+l.n) (act l i x) := by
  change OrderedPowers.act integers (point (join l h) i) x = _
  rw [collect]
  exact ordered integers (point l) (point h) l.n i x

theorem associative (a b c : Block) : join (join a b) c = join a (join b c) := by
  simp only [join, Int.natCast_add]
  congr 1 <;> grind

def empty : Block := ⟨0, 1, 0, 0⟩

def slow (b : Block) : Nat → Block
  | 0 => empty
  | n+1 => join (slow b n) b

theorem concat (b : Block) (m n : Nat) :
    join (slow b m) (slow b n) = slow b (m+n) := by
  induction n with
  | zero => simp [slow, join, empty]
  | succ n ih =>
    change join (slow b m) (join (slow b n) b) = join (slow b (m+n)) b
    rw [← associative, ih]

/-- Square the block for the high bits, then append one step on an odd bit. -/
def power (b : Block) (n : Nat) : Block :=
  if n = 0 then empty
  else
    let half := power b (n / 2)
    let twice := join half half
    if n % 2 = 1 then join twice b else twice
termination_by n
decreasing_by omega

theorem binary (b : Block) (n : Nat) : power b n = slow b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [power]
    split
    · subst n; rfl
    · simp only [ih (n/2) (by omega), concat]
      split
      · rw [← slow, show (n/2+n/2).succ = n by omega]
      · rw [show n/2+n/2 = n by omega]

def run (p s d i x : Int) : Nat → Int
  | 0 => x
  | m+1 => s + d*(i+m) + p*run p s d i x m

theorem fold (p s d i x : Int) (n : Nat) :
    let result := power ⟨1,p,s,d⟩ n
    result.n = n ∧ act result i x = run p s d i x n := by
  simp only [binary]
  induction n with
  | zero => simp [slow, empty, act, run]
  | succ n ih =>
    rw [slow, compose, ih.1, ih.2, run]
    exact ⟨by simp [join, ih.1], rfl⟩

#print axioms ordered
#print axioms collect
#print axioms compose
#print axioms associative
#print axioms concat
#print axioms binary
#print axioms fold

/-- For a fixed first difference the trajectory is an arithmetic
    progression, including when the block multiplier would be huge. -/
theorem stable (p s d x delta : Int) (n : Nat)
    (first : delta = p*x+s-x) (fixed : p*delta+d = delta) :
    run p s d 0 x n = x + delta*n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run, ih, Int.natCast_succ]
    have h := congrArg (fun a => a * (n : Int)) fixed
    grind

#print axioms stable
end Shift
