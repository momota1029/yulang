import Yulang.PrimitiveMemo

/-! Local transformations of the script VM. Neither encompasses a
    request, an invocation, a public initializer or a control transfer. -/
namespace Yulang.ScriptBatches

section Selection

variable {S V : Type}

/-- Read the chosen operand in the *current* register file. None models
    a failed read. Writes also maintain the current first-write logs. -/
abbrev Lane (S V : Type) := Bool → S → Option V

variable (test : S → Option Bool) (write : Nat → V → S → S)

def separate : List (Lane S V) → Nat → S → Option S
  | [], _, s => some s
  | x :: xs, i, s => do
    let b ← test s
    let v ← x b s
    separate xs (i+1) (write i v s)

def together (b : Bool) : List (Lane S V) → Nat → S → Option S
  | [], _, s => some s
  | x :: xs, i, s => do
    let v ← x b s
    together b xs (i+1) (write i v s)

/-- The guard lives before the first destination. Other inputs may even
    be results of earlier lanes. No premise on unselected operands. -/
theorem select_exact (first : Nat)
    (stable : ∀ i, first ≤ i → ∀ v s, test (write i v s) = test s)
    (xs : List (Lane S V)) (i : Nat) (s : S) (b : Bool)
    (start : first ≤ i) (bit : test s = some b) :
    together write b xs i s = separate test write xs i s := by
  induction xs generalizing i s with
  | nil => rfl
  | cons x xs ih =>
    simp only [together, separate, bit, bind, Option.bind]
    cases h : x b s with
    | none => rfl
    | some v =>
      exact ih (i+1) (write i v s) (Nat.le.step start) ((stable i start v s).trans bit)

end Selection

section Lists
open PrimitiveMemo

/-- Leaf values are exact. Join keys are immutable node identities.
    A miss may construct a different identity with the same contents. -/
inductive Key (A R : Type) where
  | one (x : A)
  | chunk (xs : List A)
  | join (left right : R)
deriving DecidableEq

variable {A R I : Type} [DecidableEq A] [DecidableEq R] [DecidableEq I]

def contents (items : R → List A) : Key A R → List A
  | .one x => [x]
  | .chunk xs => xs
  | .join l r => items l ++ items r

variable (items : R → List A) (make : Key A R → R) (bucket : Key A R → I)

def Sound (t : Table I (Key A R) R) : Prop :=
  ∀ i k r, t i = some (k, r) → items r = contents items k

/-- Soundness only concerns the sequence. In particular, equality of
    old and fresh allocation identities is not a premise. -/
theorem node_exact (fresh : ∀ k, items (make k) = contents items k)
    (t : Table I (Key A R) R) (ok : Sound items t) (k : Key A R) :
    items (lookup make bucket t k).1 = contents items k ∧
    Sound items (lookup make bucket t k).2 := by
  have put : Sound items (fun i => if i = bucket k then some (k, make k) else t i) := by
    intro i x r h
    dsimp only at h
    split at h
    · cases h
      exact fresh _
    · exact ok _ _ _ h
  unfold lookup
  split
  · next old r h =>
      split
      · next eq => subst old; exact ⟨ok _ _ _ h, ok⟩
      · exact ⟨fresh _, put⟩
  · exact ⟨fresh _, put⟩

/-- The second query uses the actual result of the first. Even both
    queries mapping to the same bucket preserves the list and table. -/
theorem cons_exact (fresh : ∀ k, items (make k) = contents items k)
    (t : Table I (Key A R) R) (ok : Sound items t) (x : A) (tail : R) :
    let a := lookup make bucket t (.one x)
    let b := lookup make bucket a.2 (.join a.1 tail)
    items b.1 = x :: items tail ∧ Sound items b.2 := by
  obtain ⟨head, valid⟩ := node_exact items make bucket fresh t ok (.one x)
  obtain ⟨both, final⟩ := node_exact items make bucket fresh _ valid
    (.join (lookup make bucket t (.one x)).1 tail)
  exact ⟨both.trans (congrArg (fun ys => ys ++ items tail) head), final⟩

end Lists

section Columns

variable {A : Type} [DecidableEq A]

/-- The lengths are packed separately. Only the concatenation is shared,
    so the boundaries of the previous rows need not be the current ones. -/
def column (old : Option (List A)) (rows : List (List A)) : List A :=
  match old with
  | some xs => if xs = rows.flatten then xs else rows.flatten
  | none => rows.flatten

theorem column_exact (old : Option (List A)) (rows : List (List A)) (acc : List A) :
    acc ++ column old rows = rows.foldl (· ++ ·) acc := by
  have h : column old rows = rows.flatten := by
    cases old with
    | none => rfl
    | some xs => simp [column]
  rw [h]
  clear h
  induction rows generalizing acc with
  | nil => simp
  | cons x xs ih => simp [← ih]

end Columns

section DecimalBatch

variable {A B : Type} (parse : A → Option B)

/-- The original left fold stops at the first rejected field. -/
def readFields : List B → List A → Option (List B)
  | acc, [] => some acc
  | acc, x :: xs => do
    let n ← parse x
    readFields (acc ++ [n]) xs

/-- Build one column in input order. No partial prefix escapes. -/
theorem readFields_exact (acc : List B) (xs : List A) :
    readFields parse acc xs = (xs.mapM parse).map (acc ++ ·) := by
  induction xs generalizing acc with
  | nil => simp [readFields]
  | cons x xs ih =>
    cases h : parse x with
    | none => simp [readFields, List.mapM_cons, h]
    | some n =>
      simp only [readFields, List.mapM_cons, h, pure, bind, Option.bind]
      rw [ih]
      cases xs.mapM parse <;> simp

/-- The library has checked the minimum header size. For nonempty
    input, an empty output therefore encodes precisely a failed fold. -/
theorem nonempty_batch_exact (x : A) (xs : List A) :
    (match ((x :: xs).mapM parse).getD [] with
      | [] => none
      | ys => some ys) = readFields parse [] (x :: xs) := by
  rw [readFields_exact]
  cases h : parse x with
  | none => simp [List.mapM_cons, h]
  | some n => cases ht : xs.mapM parse <;> simp [List.mapM_cons, h, ht]

/-- A single entry holds only a successfully decoded column. Replacement,
    eviction and skipping an insertion may all supply a different valid
    entry on the next call. The key includes each original field. -/
theorem reuse_fields_exact [DecidableEq A] (x : A) (xs : List A)
    (key : List A) (values : List B) (valid : key.mapM parse = some values) :
    (if key = x :: xs then some values else (x :: xs).mapM parse) =
      readFields parse [] (x :: xs) := by
  rw [readFields_exact]
  split
  · subst key
    simp [valid]
  · simp

end DecimalBatch
end Yulang.ScriptBatches
