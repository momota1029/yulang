/-!
# A checkpoint for provisional value selection

Only scalar state may be overwritten. Edge rows may grow at their tail,
and the number of existing rows stays fixed. Tables with arbitrary edits
are part of the saved scalar state. This model does not check the write
set of a particular implementation.
-/
namespace Yulang.ValueCheckpoint

variable {n : Nat} {Values Fixed Result : Type}

structure State (n : Nat) (Values Fixed : Type) where
  rows : Fin n → List Nat
  values : Values
  fixed : Fixed

structure Saved (n : Nat) (Values : Type) where
  lengths : Fin n → Nat
  values : Values

def save (s : State n Values Fixed) : Saved n Values :=
  ⟨fun i => (s.rows i).length, s.values⟩

def restore (old : Saved n Values) (s : State n Values Fixed) : State n Values Fixed :=
  ⟨fun i => (s.rows i).take (old.lengths i), old.values, s.fixed⟩

def Extends (a b : State n Values Fixed) : Prop :=
  a.fixed = b.fixed ∧ ∀ i, ∃ tail, b.rows i = a.rows i ++ tail

theorem rollback {a b : State n Values Fixed} (ok : Extends a b) :
    restore (save a) b = a := by
  have rows : (fun i => (b.rows i).take (a.rows i).length) = a.rows := by
    funext i
    obtain ⟨tail, h⟩ := ok.2 i
    rw [h, List.take_left]
  unfold restore save
  simp only [rows, ← ok.1]

/-- A successful trial only licenses continuation. On a failed trial
replay the diagnostic path. Neither may observe the trial's writes. -/
theorem resume {a b : State n Values Fixed} (ok : Extends a b) (success : Bool)
    (proceed diagnose : State n Values Fixed → Result) :
    (if success then proceed else diagnose) (restore (save a) b) =
      (if success then proceed a else diagnose a) := by
  rw [rollback ok]
  cases success <;> rfl

end Yulang.ValueCheckpoint

/-! A probe and its parent can both keep running. Each slot holds one
version. Fork promotes the source tables too. All edits are extensional.
The backing allocation is private after the first edit until the next fork. -/
namespace Yulang.ValueCheckpoint.Versions

inductive Block (α : Type) where
  | owned (value : α)
  | shared (value : α)

variable {α : Type}

def Block.read : Block α → α
  | .owned a | .shared a => a

def Block.edit (f : α → α) (b : Block α) := Block.owned (f b.read)

abbrev Heap (α : Type) := Nat → Nat → α

inductive Op (α : Type) where
  | fork (src dst : Nat)
  | edit (slot key : Nat) (f : α → α)

def original (h : Heap α) : Op α → Heap α
  | .fork src dst => fun i => if i = dst then h src else h i
  | .edit slot key f => fun i j =>
      if i = slot ∧ j = key then f (h i j) else h i j

def versioned (h : Heap (Block α)) : Op α → Heap (Block α)
  | .fork src dst => fun i j =>
      if i = dst ∨ i = src then .shared (h src j).read else h i j
  | .edit slot key f => fun i j =>
      if i = slot ∧ j = key then (h i j).edit f else h i j

def view (h : Heap (Block α)) : Heap α := fun i j => (h i j).read

theorem step (h : Heap (Block α)) (op : Op α) :
    view (versioned h op) = original (view h) op := by
  funext i j
  cases op with
  | fork src dst =>
    by_cases hd : i = dst
    · simp [view, versioned, original, hd, Block.read]
    by_cases hs : i = src
    · subst i
      simp [view, versioned, original, hd, Block.read]
    simp [view, versioned, original, hd, hs]
  | edit slot key f =>
    by_cases he : i = slot ∧ j = key <;>
      simp [view, versioned, original, he, Block.edit, Block.read]

theorem trace (h : Heap (Block α)) (ops : List (Op α)) :
    view (ops.foldl versioned h) = ops.foldl original (view h) := by
  induction ops generalizing h with
  | nil => rfl
  | cons op tail ih => simp only [List.foldl_cons, ih, step]

/-- Upper bound on payload copied before the next fork. A uniquely
owned frozen buffer may cost less. -/
def copied (size : α → Nat) : Block α → List (α → α) → Nat
  | _, [] => 0
  | b, f :: fs =>
    (match b with | .shared a => size a | .owned _ => 0) + copied size (b.edit f) fs

theorem local_edits (size : α → Nat) (x : α) (fs : List (α → α)) :
    copied size (.owned x) fs = 0 := by
  induction fs generalizing x with
  | nil => rfl
  | cons f fs ih => simp [copied, Block.edit, Block.read, ih]

theorem first_edit (size : α → Nat) (x : α) (f : α → α) (fs : List (α → α)) :
    copied size (.shared x) (f :: fs) = size x := by
  simp [copied, Block.edit, local_edits]

end Yulang.ValueCheckpoint.Versions

/-! A branch on fixed constraints. Coordinates may be edited repeatedly.
Exchanging the contents with each entry also produces a replayable branch.
Append-only rows use the prefix lemma in rollback above for the backward
direction. Only scalar caps are played forward. -/
namespace Yulang.ValueCheckpoint.Trail

variable {α : Type}

abbrev Store (α : Type) := Nat → α
abbrev Edit (α : Type) := Nat × α

def put (s : Store α) (e : Edit α) : Store α :=
  fun i => if i = e.1 then e.2 else s i

def exchange (s : Store α) (e : Edit α) : Store α × Edit α :=
  (put s e, (e.1, s e.1))

theorem twice (s : Store α) (e : Edit α) :
    exchange (exchange s e).1 (exchange s e).2 = (s, e) := by
  rcases e with ⟨k, a⟩
  apply Prod.ext
  · funext i
    by_cases h : i = k <;> simp [exchange, put, h]
  · simp [exchange, put]

/-- The second output is in reverse execution order. -/
def run (s : Store α) : List (Edit α) → Store α × List (Edit α)
  | [] => (s, [])
  | e :: es =>
    let (next, old) := exchange s e
    let (final, trail) := run next es
    (final, trail ++ [old])

theorem append (s : Store α) (a b : List (Edit α)) :
    run s (a ++ b) =
      ((run (run s a).1 b).1, (run (run s a).1 b).2 ++ (run s a).2) := by
  induction a generalizing s with
  | nil => simp [run]
  | cons e es ih => simp [run, ih, List.append_assoc]

theorem restore (s : Store α) (edits : List (Edit α)) :
    run (run s edits).1 (run s edits).2 = (s, edits) := by
  induction edits generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [run, append, ih]
    simpa [run] using congrArg (fun p : Store α × Edit α => (p.1, p.2 :: es)) (twice s e)

theorem writes (s : Store α) (edits : List (Edit α)) :
    (run s edits).1 = edits.foldl put s ∧ (run s edits).2.length = edits.length := by
  induction edits generalizing s with
  | nil => simp [run]
  | cons e es ih =>
    simp [run, (ih (exchange s e).1).1, (ih (exchange s e).1).2]
    rfl

/-- A nested failure discards only the inner writes. -/
theorem nested (s : Store α) (a b : List (Edit α)) :
    run (run s (a ++ b)).1 (run (run s a).1 b).2 = ((run s a).1, b) := by
  rw [append]
  exact restore _ _

end Yulang.ValueCheckpoint.Trail

/-! A fork shares an immutable array and takes the current edits and
tail by value. Only the visible prefix consults the edit map. This is
a pointwise model of lookup, independent of the map representation. -/
namespace Yulang.ValueCheckpoint.Overlay

structure Version (α : Type) where
  base : Array α
  shared : Nat
  covered : shared ≤ base.size
  edits : Nat → Option α
  tail : List α

variable {α : Type}

def initial (xs : Array α) : Version α :=
  ⟨xs, xs.size, Nat.le_refl _, fun _ => none, []⟩

def read (v : Version α) (i : Nat) : Option α :=
  if i < v.shared then (v.edits i).or v.base[i]? else v.tail[i - v.shared]?

def Agrees (v : Version α) (xs : List α) : Prop :=
  xs.length = v.shared + v.tail.length ∧ ∀ i, read v i = xs[i]?

theorem start (xs : Array α) : Agrees (initial xs) xs.toList := by
  refine ⟨by simp [initial], fun i => ?_⟩
  by_cases h : i < xs.size
  · simp [read, initial, h, Option.or]
  · simp [read, initial, h]

inductive Edit (α : Type) where
  | set (i : Nat) (a : α)
  | push (a : α)
  | truncate (n : Nat)

def edit (v : Version α) : Edit α → Version α
  | .set i a =>
    if i < v.shared then
      {v with edits := fun j => if j = i then some a else v.edits j}
    else {v with tail := v.tail.set (i - v.shared) a}
  | .push a => {v with tail := v.tail ++ [a]}
  | .truncate n =>
    ⟨v.base, min n v.shared, Nat.le_trans (Nat.min_le_right _ _) v.covered,
     v.edits, v.tail.take (n - v.shared)⟩

def copyEdit (xs : List α) : Edit α → List α
  | .set i a => xs.set i a
  | .push a => xs ++ [a]
  | .truncate n => xs.take n

theorem step {v : Version α} {xs : List α} (h : Agrees v xs) (e : Edit α) :
    Agrees (edit v e) (copyEdit xs e) := by
  obtain ⟨len, eq⟩ := h
  cases e with
  | set i a =>
    constructor
    · by_cases hi : i < v.shared <;> simp [copyEdit, edit, hi, len]
    intro j
    specialize eq j
    simp only [copyEdit, List.getElem?_set, ← eq]
    by_cases hi : i < v.shared
    · by_cases ij : i = j
      · subst j
        simp [read, edit, hi, show i < xs.length by omega, Option.or]
      · simp [read, edit, hi, ij, Ne.symm ij]
    by_cases hj : j < v.shared
    · simp [read, edit, hi, hj, show i ≠ j by omega]
    · have same : i - v.shared = j - v.shared ↔ i = j := by omega
      have valid : i - v.shared < v.tail.length ↔ i < xs.length := by omega
      simp only [edit, ite_eq_right hi, read, ite_eq_right hj, List.getElem?_set, same, valid]
  | push a =>
    refine ⟨by simp [copyEdit, edit, len, Nat.add_assoc], fun i => ?_⟩
    by_cases hi : i < xs.length
    · rw [copyEdit, List.getElem?_append_left hi, ← eq i]
      by_cases hs : i < v.shared
      · simp [read, edit, hs]
      · have ht : i - v.shared < v.tail.length := by omega
        simp only [read, edit, ite_eq_right hs, List.getElem?_append_left ht]
    · have hs : ¬ i < v.shared := by omega
      have ht : v.tail.length ≤ i - v.shared := by omega
      simp only [read, edit, ite_eq_right hs, copyEdit, List.getElem?_append_right ht,
        List.getElem?_append_right (Nat.le_of_not_lt hi), len, Nat.sub_add_eq]
  | truncate n =>
    constructor
    · simp only [copyEdit, edit, List.length_take]
      omega
    intro i
    specialize eq i
    simp only [copyEdit, edit, read, List.getElem?_take] at eq ⊢
    by_cases hn : n ≤ v.shared
    · rw [Nat.min_eq_left hn, Nat.sub_eq_zero_of_le hn]
      by_cases hi : i < n
      · simp only [ite_eq_left hi, ite_eq_left (show i < v.shared by omega)] at eq ⊢
        exact eq
      · simp [hi]
    · rw [Nat.min_eq_right (by omega)]
      by_cases hi : i < v.shared
      · simp only [ite_eq_left hi, ite_eq_left (show i < n by omega)] at eq ⊢
        exact eq
      · have ht : i - v.shared < n - v.shared ↔ i < n := by omega
        simp only [ite_eq_right hi] at eq ⊢
        simp only [ht, eq]

/-- Even a stale edit at the first discarded index cannot mask a new vertex. -/
theorem reuse (v : Version α) (n : Nat) (h : n ≤ v.shared) (a : α) :
    read (edit (edit v (.truncate n)) (.push a)) n = some a := by
  simp [read, edit, Nat.min_eq_left h, Nat.sub_eq_zero_of_le h]

inductive Op (α : Type) where
  | fork (src dst : Nat)
  | change (slot : Nat) (e : Edit α)

def run {β : Type} (apply : β → Edit α → β) (heap : Nat → β) : Op α → Nat → β
  | .fork src dst => fun i => if i = dst then heap src else heap i
  | .change slot e => fun i => if i = slot then apply (heap i) e else heap i

/-- Any live version can fork again, including one with edits and a local tail. -/
theorem trace (ops : List (Op α)) (h : Nat → Version α) (xs : Nat → List α)
    (ok : ∀ i, Agrees (h i) (xs i)) :
    ∀ i, Agrees (ops.foldl (run edit) h i) (ops.foldl (run copyEdit) xs i) := by
  induction ops generalizing h xs with
  | nil => exact ok
  | cons op ops ih =>
    apply ih
    intro i
    cases op <;> simp only [run] <;> split <;> first | exact ok _ | exact step (ok _) _

end Yulang.ValueCheckpoint.Overlay
