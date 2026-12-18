/-! Exact reuse of pure primitive results between script runs.

A key includes the opcode and every operand. The complete output tuple is
one value. The script state can include the external input stream, handler
stack, registers, trace and a terminal outcome. Only the pure calculation
may be skipped. The transition that writes to registers, records snapshots
or performs an observation still runs once, with the current state.
-/
namespace Yulang.PrimitiveMemo

variable {K V S I : Type} [DecidableEq K] [DecidableEq I]

abbrev Table (I K V : Type) := I → Option (K × V)

variable (eval : K → V) (bucket : K → I)

def Valid (t : Table I K V) : Prop :=
  ∀ i k v, t i = some (k, v) → v = eval k

omit [DecidableEq K] [DecidableEq I] in
theorem empty_valid : Valid (I := I) eval (fun _ => none) := by
  intro i k v h
  cases h

def lookup (t : Table I K V) (k : K) : V × Table I K V :=
  match t (bucket k) with
  | some (old, v) =>
    if old = k then (v, t)
    else (eval k, fun i => if i = bucket k then some (k, eval k) else t i)
  | none => (eval k, fun i => if i = bucket k then some (k, eval k) else t i)

theorem lookup_exact (t : Table I K V) (ok : Valid eval t) (k : K) :
    (lookup eval bucket t k).1 = eval k ∧ Valid eval (lookup eval bucket t k).2 := by
  have put : Valid eval (fun i => if i = bucket k then some (k, eval k) else t i) := by
    intro i x v h
    dsimp only at h
    split at h
    · cases h
      rfl
    · exact ok i x v h
  unfold lookup
  split
  · next old v h =>
      split
      · next e =>
          subst old
          exact ⟨ok _ _ _ h, ok⟩
      · exact ⟨rfl, put⟩
  · exact ⟨rfl, put⟩

variable (query : S → Option K) (advance : S → Option V → S)

def plain : Nat → S → S
  | 0, s => s
  | n+1, s => plain n (advance s ((query s).map eval))

def cached : Nat → S → Table I K V → S × Table I K V
  | 0, s, t => (s, t)
  | n+1, s, t =>
    match query s with
    | none => cached n (advance s none) t
    | some k =>
      let (v, t') := lookup eval bucket t k
      cached n (advance s (some v)) t'

/-- The next key may depend on previous answers and live effects.
    A valid final table is usable with any next initial state, including
    after an aborted run. Bucket collisions require no assumptions. -/
theorem replay (n : Nat) (s : S) (t : Table I K V) (ok : Valid eval t) :
    (cached eval bucket query advance n s t).1 = plain eval query advance n s ∧
    Valid eval (cached eval bucket query advance n s t).2 := by
  induction n generalizing s t with
  | zero => exact ⟨rfl, ok⟩
  | succ n ih =>
    cases h : query s with
    | none =>
      simp only [cached, plain, h, Option.map_none]
      exact ih _ _ ok
    | some k =>
      obtain ⟨ans, valid⟩ := lookup_exact eval bucket t ok k
      simp only [cached, plain, h, Option.map_some, ans]
      exact ih _ _ valid

end Yulang.PrimitiveMemo
