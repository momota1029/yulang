import Std

/-! §5 and §8.5. Host state is outside the captured suffix. The
interpreter receives an operation only after lexical dispatch. -/
namespace Yulang.NativeRequests

variable {A S R : Type}

def dispatch (caught : Option A) (native : Bool) (run : S → A × S) (s : S) :
    Option A × S :=
  match caught with
  | some a => (some a, s)
  | none => if native then let p := run s; (some p.1, p.2) else (none, s)

theorem handled (a : A) (native : Bool) (run : S → A × S) (s : S) :
    dispatch (some a) native run s = (some a, s) := rfl

theorem denied (run : S → A × S) (s : S) :
    dispatch none false run s = (none, s) := rfl

/-- Finite prefix of a multi-shot accept, given completed requests. -/
def resume (k : A → R) (events : List A) : List R := events.map k

theorem one_suffix (k : A → R) (before after : List A) (a : A) :
    resume k (before ++ a :: after) = resume k before ++ k a :: resume k after := by
  simp [resume]

structure Slots where
  next : Nat
  live : Nat → Bool

def reserve (s : Slots) : Slots :=
  ⟨s.next + 1, fun i => if i = s.next then true else s.live i⟩

def spend (s : Slots) (slot : Nat) : Bool × Slots :=
  (s.live slot, ⟨s.next, fun i => if i = slot then false else s.live i⟩)

theorem fresh (s : Slots) (bound : ∀ i, s.next ≤ i → s.live i = false) :
    s.live s.next = false ∧ (reserve s).live s.next = true ∧
    (∀ i, (reserve s).next ≤ i → (reserve s).live i = false) := by
  refine ⟨bound _ (Nat.le_refl _), by simp [reserve], ?_⟩
  intro i h
  change s.next + 1 ≤ i at h
  simp [reserve, show i ≠ s.next by omega, bound i (by omega)]

theorem once (s : Slots) (i : Nat) : (spend (spend s i).2 i).1 = false := by
  simp [spend]

theorem other_slot (s : Slots) (i j : Nat) (ne : j ≠ i) :
    (spend (spend s i).2 j).1 = (spend s j).1 := by
  simp [spend, ne]

structure Output where
  code : Option Int
  stdout : List UInt8
  stderr : List UInt8

def complete : Except String (Option Int × List UInt8 × List UInt8) → Except String Output
  | .error msg => .error msg
  | .ok (status, out, err) => .ok ⟨status, out, err⟩

theorem child_exit (status : Option Int) (out err : List UInt8) :
    complete (.ok (status, out, err)) = .ok ⟨status, out, err⟩ := rfl

theorem child_failure (msg : String) : complete (.error msg) = .error msg := rfl

/-- Input after the provider has delimited and decoded the lines. -/
def readLine : List A → Option A × List A
  | [] => (none, [])
  | line :: rest => (some line, rest)

theorem read_next (line : A) (rest : List A) :
    readLine (line :: rest) = (some line, rest) := rfl

theorem eof : readLine ([] : List A) = (none, []) := rfl

theorem ordered (le : A → A → Bool)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (total : ∀ a b, (le a b || le b a) = true) (xs : List A) :
    (xs.mergeSort le).Pairwise (fun a b => le a b = true) ∧
    (xs.mergeSort le).Perm xs :=
  ⟨List.pairwise_mergeSort trans total xs, List.mergeSort_perm xs le⟩

structure Limits where
  headers : Nat
  body : Nat

abbrev Headers := List (String × List UInt8)

/-- Projecting names and values separately keeps repeated names and
arbitrary octets, provided the two columns keep their common order. -/
theorem header_columns (xs : Headers) :
    (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
  induction xs with
  | nil => rfl
  | cons h t ih => simp [ih]

/-- §8.5 observes the arrival order of values for a given name.
The transport supplies an ASCII normalizer on validated field names. -/
def valuesFor (name : String) (xs : Headers) : List (List UInt8) :=
  xs.filterMap fun p => if p.1 = name then some p.2 else none

theorem normalized_values (lower : String → String) (name : String) (xs : Headers) :
    valuesFor name (xs.map fun p => (lower p.1, p.2)) =
      xs.filterMap (fun p => if lower p.1 = name then some p.2 else none) := by
  simp [valuesFor, List.filterMap_map, Function.comp_def]

structure Message (α : Type) where
  headers : α
  body : List UInt8

def fits (size : A → Nat) (limit : Limits) (m : Message A) :=
  size m.headers ≤ limit.headers ∧ m.body.length ≤ limit.body

/-- Supply actual lengths and the deadline outcome at the host boundary.
The status does not affect the decision. -/
def bounded (size : A → Nat) (limit : Limits) (sent : Message A)
    (timely : Bool) (status : Nat) (received : Message A) : Option (Nat × Message A) :=
  if size sent.headers ≤ limit.headers ∧ sent.body.length ≤ limit.body ∧
      timely = true ∧ size received.headers ≤ limit.headers ∧ received.body.length ≤ limit.body
  then some (status, received) else none

theorem within_limits (size : A → Nat) (limit : Limits) (sent : Message A)
    (timely : Bool) (status : Nat) (received : Message A) (reply : Nat × Message A) :
    bounded size limit sent timely status received = some reply ↔
    fits size limit sent ∧ timely = true ∧ fits size limit received ∧
      (status, received) = reply := by
  unfold bounded fits
  split
  · rename_i h
    obtain ⟨a, b, t, c, d⟩ := h
    simp [a, b, t, c, d]
  · rename_i h
    constructor
    · intro eq
      cases eq
    · rintro ⟨⟨a, b⟩, t, ⟨c, d⟩, _⟩
      exact (h ⟨a, b, t, c, d⟩).elim

end Yulang.NativeRequests
