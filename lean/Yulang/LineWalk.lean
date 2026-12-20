import Std

/-! The line view in std/text/str.yu includes LF in each terminated
line. Every input has one last fragment, possibly empty. Model the cursor
on bytes. The pending fragment is stored in reverse order. -/
namespace Yulang.LineWalk

abbrev Bytes := List UInt8

def rows (pending : Bytes) : Bytes → List Bytes
  | [] => [pending.reverse]
  | b :: bs =>
    if b = 10 then (b :: pending).reverse :: rows [] bs
    else rows (b :: pending) bs

-- Read at most the next LF before passing the current line to step.
-- State can include a trace of the lines, so order matters.
def walk {σ : Type} (step : σ → Bytes → σ) (s : σ) (pending : Bytes) : Bytes → σ
  | [] => step s pending.reverse
  | b :: bs =>
    if b = 10 then walk step (step s (b :: pending).reverse) [] bs
    else walk step s (b :: pending) bs

theorem fold_eq {σ : Type} (step : σ → Bytes → σ) (s : σ) (pending bs : Bytes) :
    walk step s pending bs = (rows pending bs).foldl step s := by
  induction bs generalizing s pending with
  | nil => simp [rows, walk]
  | cons b bs ih =>
    by_cases h : b = 10 <;> simp [rows, walk, h, ih]

theorem length_eq (pending bs : Bytes) :
    (rows pending bs).length = bs.count 10 + 1 := by
  induction bs generalizing pending with
  | nil => simp [rows]
  | cons b bs ih =>
    by_cases h : b = 10 <;> simp [rows, h, ih]

private theorem scan (p q r : Bytes) (h : 10 ∉ q) :
    rows p (q ++ r) = rows (q.reverse ++ p) r := by
  induction q generalizing p with
  | nil => simp
  | cons b q ih =>
    have hb : b ≠ 10 := fun e => h (by simp [e])
    have hq : 10 ∉ q := fun m => h (List.mem_cons_of_mem b m)
    simp [rows, hb, ih (b :: p) hq]

-- Advancing past a complete line leaves the suffix at a fresh line start.
theorem advance (line rest : Bytes) (h : 10 ∉ line) :
    rows [] (line ++ 10 :: rest) = (line ++ [10]) :: rows [] rest := by
  rw [scan _ _ _ h]
  simp [rows]

theorem last_line (line : Bytes) (h : 10 ∉ line) : rows [] line = [line] := by
  simpa [rows] using scan [] line [] h

end Yulang.LineWalk
