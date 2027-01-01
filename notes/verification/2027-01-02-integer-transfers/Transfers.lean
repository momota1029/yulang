/-! Model of integer payload reuse and a batch reading a disjoint prefix. -/
namespace IntegerTransfers

-- The generic operation replaces the destination with an untagged
-- value. The direct path reuses only an existing plain integer cell.
inductive Scalar (A : Type) where
  | number (n : Int)
  | other (x : A)

inductive Slot (A : Type) where
  | plain (v : Scalar A)
  | other (x : A) -- tagged or not a scalar

variable {A : Type}
def direct (old : Slot A) (v : Scalar A) : Slot A :=
  match v, old with
  | .number n, .plain (.number _) => .plain (.number n)
  | incoming, _ => .plain incoming

theorem direct_exact (old : Slot A) (v : Scalar A) : direct old v = .plain v := by
  cases v with
  | other => cases old <;> rfl
  | number =>
    cases old with
    | other => rfl
    | plain previous => cases previous <;> rfl

#print axioms direct_exact

-- The write log is taken before choosing whether to reuse the payload.
def replaceInt (old incoming : Int) : Int :=
  if incoming = 0 then
    if old = 0 then old else 0
  else incoming

theorem payload (old incoming : Int) : replaceInt old incoming = incoming := by
  unfold replaceInt
  split <;> simp_all

-- A single magnitude word and sign are sufficient for the word trial.
-- Neither a missing word nor a truncated multiple-word number is a hit.
def oneWord (z : Int) : Option (Bool × Nat) :=
  if 0 < z.natAbs ∧ z.natAbs < 2^64 then some (decide (z < 0), z.natAbs)
  else none

theorem equal_word (x y : Int) (w : Bool × Nat)
    (hx : oneWord x = some w) (hy : oneWord y = some w) : x = y := by
  unfold oneWord at hx hy
  split at hx <;> try contradiction
  split at hy <;> try contradiction
  have eq := Option.some.inj (hx.trans hy.symm)
  simp at eq
  omega

#print axioms equal_word

variable {S V : Type}
variable (read : Nat → S → Option V) (write : Nat → V → S → S)

-- A failed read keeps the state after any earlier writes.
def walk (src dst : Nat) : Nat → S → Bool × S
  | 0, s => (true, s)
  | n + 1, s =>
    match read src s with
    | none => (false, s)
    | some v => walk (src + 1) (dst + 1) n (write dst v s)

-- The source of each field is start + offset, and all of it is
-- before the first output. The other arm need satisfy no premise.
theorem read_prefix (first : Nat)
    (stable : ∀ i j, first ≤ i → j < first → ∀ v s, read j (write i v s) = read j s)
    (initial : S) (n src dst : Nat) (s : S)
    (same : ∀ j, j < first → read j s = read j initial)
    (before : src + n ≤ first) (after : first ≤ dst) :
    walk read write src dst n s =
      walk (fun j _ => read j initial) write src dst n s := by
  induction n generalizing src dst s with
  | zero => rfl
  | succ n ih =>
    rw [walk, walk, same src (by omega)]
    cases h : read src initial with
    | none => rfl
    | some v =>
      apply ih (src + 1) (dst + 1) (write dst v s)
      · intro j hj
        exact (stable dst j after hj v s).trans (same j hj)
      · omega
      · omega

#print axioms payload
#print axioms read_prefix
end IntegerTransfers
