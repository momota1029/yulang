/-! Append to the checked SelectionJoins model from 2027-01-02-selection-demand.
    An address contains a body index and a relative instruction offset.
    Only the offset and the signed literal go in the prepared operand. -/
namespace IntegerSelection
open SelectionJoins

abbrev Address := Nat × Nat

structure Immediate where
  value : Int32
  offset : UInt16

def prepare (k : Int) (atBody : Nat) : Option Immediate :=
  if -2^31 ≤ k ∧ k < 2^31 ∧ atBody < UInt16.size then
    some ⟨Int32.ofInt k, UInt16.ofNat atBody⟩
  else none

theorem prepare_exact {k : Int} {j : Nat} {c : Immediate}
    (ok : prepare k j = some c) :
    c.value.toInt = k ∧ c.offset.toNat = j := by
  unfold prepare at ok
  split at ok
  · next h =>
    cases ok
    refine ⟨Int32.toInt_ofInt_of_le h.1 h.2.1, ?_⟩
    change j % UInt16.size = j
    exact Nat.mod_eq_of_lt h.2.2
  · contradiction

variable {S K V : Type} (num : Int → V)
    (old : Address → Option Int) (live : Address → S → Option V) (invalid : Bool)

-- On invalidation even a previously embedded number uses the live image,
-- at the instruction offset saved with that number.
def read (a : Address) (s : S) : Option V :=
  match (old a).bind (fun k => prepare k a.2) with
  | none => live a s
  | some c =>
    if invalid then live (a.1, c.offset.toNat) s else some (num c.value.toInt)

-- old identifies integer literals in the checked body. Captures, text
-- replacements, missing operands and wide integers still use live.
theorem read_exact
    (stable : invalid = false → ∀ a k, old a = some k → ∀ s, live a s = some (num k)) :
    read num old live invalid = live := by
  funext a s
  unfold read
  cases h : old a with
  | none => rfl
  | some k =>
    simp only [Option.bind_some]
    cases p : prepare k a.2 with
    | none => rfl
    | some c =>
      obtain ⟨value, offset⟩ := prepare_exact p
      cases hi : invalid with
      | true => simp [offset]
      | false => simp [value, stable hi a k h s]

-- No guards gives the standalone assignment. A single guard gives the
-- two arms. Longer lists select the first true guard or the default.
-- run passes the updated state to each read and preserves the written
-- prefix even if the next chosen operand fails.
theorem stores_exact
    (stable : invalid = false → ∀ a k, old a = some k → ∀ s, live a s = some (num k))
    (test : Nat → S → Option Bool) (write : Nat → V → S → S)
    (first : Nat) (rows : List (Nat × K)) (fallback : K)
    (before : ∀ row ∈ rows, row.1 < first)
    (kept : ∀ i g, first ≤ i → g < first → ∀ v s, test g (write i v s) = test g s)
    (fields : List (K → Address)) (s : S) :
    (let key := choose test fallback s rows
     run write (fun f t => key.bind (fun k => read num old live invalid (f k) t))
       fields first s) =
    run write (fun f t => eval test live t (project rows fallback f)) fields first s := by
  rw [read_exact num old live invalid stable]
  exact (share_exact test live write first rows fallback before kept fields s).symm

#print axioms prepare_exact
#print axioms read_exact
#print axioms stores_exact
end IntegerSelection
