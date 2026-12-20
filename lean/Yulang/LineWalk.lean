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

-- A block boundary is not an end of file. Keep the unfinished line
-- with the state and deliver it only after the final block.
def feed {σ : Type} (step : σ → Bytes → σ) (state : σ × Bytes) (b : UInt8) :
    σ × Bytes :=
  if b = 10 then (step state.1 (b :: state.2).reverse, [])
  else (state.1, b :: state.2)

def finish {σ : Type} (step : σ → Bytes → σ) (state : σ × Bytes) : σ :=
  step state.1 state.2.reverse

theorem feed_eq {σ : Type} (step : σ → Bytes → σ) (state : σ × Bytes) (bs : Bytes) :
    finish step (bs.foldl (feed step) state) = walk step state.1 state.2 bs := by
  induction bs generalizing state with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons, ih]
    by_cases h : b = 10 <;> simp [walk, feed, h]

theorem blocks_eq {σ : Type} (step : σ → Bytes → σ) (s : σ) (blocks : List Bytes) :
    finish step (blocks.foldl (fun acc block => block.foldl (feed step) acc) (s, [])) =
      (rows [] blocks.flatten).foldl step s := by
  rw [← List.foldl_flatten, feed_eq, fold_eq]

-- Move the LF test out of the user's fold. The second component
-- contains the unfinished suffix in the same reverse order as feed.
def splitBlock (pending : Bytes) : Bytes → List Bytes × Bytes
  | [] => ([], pending)
  | b :: bs =>
    if b = 10 then
      let later := splitBlock [] bs
      ((b :: pending).reverse :: later.1, later.2)
    else splitBlock (b :: pending) bs

def applyBlock {σ : Type} (step : σ → Bytes → σ) (state : σ × Bytes) (bs : Bytes) :
    σ × Bytes :=
  let parts := splitBlock state.2 bs
  (parts.1.foldl step state.1, parts.2)

theorem applyBlock_eq {σ : Type} (step : σ → Bytes → σ) (state : σ × Bytes) (bs : Bytes) :
    applyBlock step state bs = bs.foldl (feed step) state := by
  induction bs generalizing state with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons, ← ih]
    by_cases h : b = 10 <;> simp [applyBlock, splitBlock, feed, h]

theorem splitBlocks_eq {σ : Type} (step : σ → Bytes → σ) (s : σ) (blocks : List Bytes) :
    finish step (blocks.foldl (applyBlock step) (s, [])) =
      (rows [] blocks.flatten).foldl step s := by
  rw [show applyBlock step = fun state bs => bs.foldl (feed step) state from
    funext fun state => funext (applyBlock_eq step state)]
  exact blocks_eq step s blocks

end Yulang.LineWalk
