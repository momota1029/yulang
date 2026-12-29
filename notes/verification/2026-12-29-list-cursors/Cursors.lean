import Std

/- Assume the instruction paths agree with the table for each possible
   pair of visible inputs. Each iteration consumes one or both heads
   and appends at most one of them, or returns with an optional suffix. -/
namespace Cursors

variable {α : Type}

structure State (α : Type) where
  a : List α
  b : List α
  out : List α

def todo (s : State α) := s.a.length + s.b.length
def size (s : State α) := s.out.length + todo s

inductive Path (next : State α → State α → Prop)
    (stop : State α → List α → Prop) : State α → List α → Nat → Prop where
  | done (h : stop s result) : Path next stop s result 0
  | step (h : next s t) (rest : Path next stop t result k) :
      Path next stop s result (k+1)

variable {next : State α → State α → Prop} {stop : State α → List α → Prop}
  {s : State α} {result : List α} {k : Nat}

theorem bounded
    (progress : ∀ s t, next s t → todo t < todo s ∧ size t ≤ size s)
    (suffix : ∀ s xs, stop s xs → xs.length ≤ size s)
    (h : Path next stop s result k) :
    k ≤ todo s ∧ result.length ≤ size s := by
  induction h with
  | done endPath => exact ⟨Nat.zero_le _, suffix _ _ endPath⟩
  | step h _ ih =>
    obtain ⟨dec, keep⟩ := progress _ _ h
    exact ⟨Nat.le_trans (Nat.succ_le_succ ih.1) dec, Nat.le_trans ih.2 keep⟩

theorem same (ordinary : State α → List α)
    (moves : ∀ s t, next s t → ordinary s = ordinary t)
    (returns : ∀ s xs, stop s xs → ordinary s = xs)
    (h : Path next stop s result k) : ordinary s = result := by
  induction h with
  | done h => exact returns _ _ h
  | step h _ ih => exact (moves _ _ h).trans ih

theorem consume {left right out added a b : Nat}
    (move : 1 ≤ a+b) (ha : a ≤ left) (hb : b ≤ right) (one : added ≤ 1) :
    (left-a)+(right-b) < left+right ∧
    out+added+(left-a)+(right-b) ≤ out+left+right := by omega

#print axioms bounded
#print axioms same
#print axioms consume

end Cursors
