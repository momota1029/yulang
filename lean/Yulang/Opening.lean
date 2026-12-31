import Std

/-!
# Renaming at an opening of a polymorphic interface

Each call has its own five partial maps. The operation on a miss can
allocate an ordinary port, allocate a row, or fetch a previously bound
weak slot. It can depend on the state left by preceding operations.
In particular, equality of the final partial maps alone would not
justify reordering misses.
-/
namespace Yulang.UnifiedInference.Opening

abbrev Entries := List (Nat × Nat)
abbrev Names := Nat → Option Nat

def lookup : Entries → Names
  | [], _ => none
  | (k, v) :: xs, i => if i = k then some v else lookup xs i

def replace (k v : Nat) : Entries → Entries
  | [] => [(k,v)]
  | (j,u) :: xs => if k = j then (j,v) :: xs else (j,u) :: replace k v xs

def set (f : Names) (k v : Nat) : Names := fun i => if i = k then some v else f i

theorem replace_read (k v : Nat) (xs : Entries) :
    lookup (replace k v xs) = set (lookup xs) k v := by
  funext i
  induction xs with
  | nil => simp [lookup, set, replace]
  | cons p xs ih =>
    obtain ⟨j,u⟩ := p
    by_cases kj : k = j
    · subst j
      by_cases equal : i = k <;> simp [replace, lookup, set, equal]
    · by_cases same : i = j
      · subst i
        simp [replace, lookup, set, kj, Ne.symm kj]
      · simp [replace, lookup, kj, same, ih, set]

/-- Promotion enumerates each entry. This proof uses tail first, so
it even retains a first match among repeated keys. -/
def promote : Entries → Names
  | [] => fun _ => none
  | (k, v) :: xs => set (promote xs) k v

theorem promotion (xs : Entries) : promote xs = lookup xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨k,v⟩ := p
    funext i
    simp [lookup, promote, set, ih]

inductive Table where
  | few (xs : Entries)
  | many (f : Names)

def Table.read : Table → Names
  | .few xs => lookup xs
  | .many f => f

def Table.put (bound k v : Nat) : Table → Table
  | .many f => .many (set f k v)
  | .few xs =>
    if xs.length < bound ∨ (lookup xs k).isSome then .few (replace k v xs)
    else .many (set (promote xs) k v)

theorem put_read (t : Table) (bound k v : Nat) :
    (t.put bound k v).read = set t.read k v := by
  cases t with
  | many => rfl
  | few xs =>
    simp only [Table.put]
    split <;> simp [Table.read, replace_read, promotion]

inductive Key where
  | value | tail | list | indexed | record
  deriving DecidableEq

/-- The caller supplies a state-dependent allocator. An explicit
assignment replaces an earlier result, including a shared capture. -/
inductive Request (S : Type) where
  | intern (k : Key) (i : Nat) (fresh : S → Nat × S)
  | write (k : Key) (i v : Nat)
  | read (k : Key) (i : Nat)

variable {S T : Type}

def change (f : Key → T) (k : Key) (v : T) : Key → T :=
  fun j => if j = k then v else f j

def run (read : T → Names) (put : Key → Nat → Nat → T → T) :
    List (Request S) → (Key → T) → S → List (Option Nat) × (Key → Names) × S
  | [], t, s => ([], read ∘ t, s)
  | op :: ops, t, s =>
    let go := fun (out : Option Nat) (t' : Key → T) (s' : S) =>
      let r := run read put ops t' s'
      (out :: r.1, r.2)
    match op with
    | .intern k i alloc =>
      match read (t k) i with
      | some v => go (some v) t s
      | none =>
        let (v,s') := alloc s
        go (some v) (change t k (put k i v (t k))) s'
    | .write k i v => go (some v) (change t k (put k i v (t k))) s
    | .read k i => go (read (t k) i) t s

def direct (reqs : List (Request S)) := run id (fun _ i v f => set f i v) reqs

def insert (limit : Key → Nat) (k : Key) (i v : Nat) := Table.put (limit k) i v

theorem update (t : Key → Table) (limit : Key → Nat) (k : Key) (i v : Nat) :
    Table.read ∘ change t k (insert limit k i v (t k)) =
    change (Table.read ∘ t) k (set (t k).read i v) := by
  funext j
  by_cases e : j = k <;> simp [change, insert, put_read, e]

theorem trace (limit : Key → Nat) (ops : List (Request S)) (t : Key → Table) (s : S) :
    run Table.read (insert limit) ops t s = direct ops (Table.read ∘ t) s := by
  unfold direct
  induction ops generalizing t s with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | read k i => simp only [run, ih]; rfl
    | write k i v => simp only [run, ih, update]; rfl
    | intern k i alloc =>
      cases h : (t k).read i <;> simp only [run, Function.comp_apply, id_eq, h, ih, update]

end Yulang.UnifiedInference.Opening
