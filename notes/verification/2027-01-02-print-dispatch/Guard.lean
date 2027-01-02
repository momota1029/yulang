/- Append this file to the BitStore model with check.sh.
   The branch is prepared only when the following test uses the destination.
   The active session is a prefix of the checked tape. -/
namespace BitStore

variable {V S : Type}

def prepare (i : Nat) (next : Option (Nat × Nat)) : Option Nat :=
  match next with
  | none => none
  | some (r, dst) =>
    if r = i ∧ dst + 1 < 2 ^ 32 then some dst else none

-- At normal entry pc is the successor of the store.
-- At a direct entry to Unless there is no preceding prepared step to run.
theorem selected_guard (s : State V S) (i pc limit dst : Nat)
    (next : Option (Nat × Nat)) (h : prepare i next = some dst)
    (cond : Bool) (read : Bool → Option Bool)
    (notify : Nat → Bool → S → Option S)
    (snapshot : Nat → (Nat → Cell V) → S → Option S) :
    (do
      let b ← read cond
      let history ← notify i b s.log
      let log ← snapshot i s.cells history
      let t := put s i (update (s.cells i) b) log
      return (t, some (if pc < limit then branch pc dst b else ⟨pc, none⟩)))
    =
    (do
      let b ← read cond
      let history ← notify i b s.log
      let log ← snapshot i s.cells history
      let t := put s i (.plain b) log
      return (t, guard t.cells pc (if pc < limit then next else none))) := by
  have eq : next = some (i, dst) := by
    cases next with
    | none => simp [prepare] at h
    | some pair =>
      obtain ⟨test, target⟩ := pair
      simp only [prepare] at h
      split at h
      · rename_i ht
        simp [ht.1, Option.some.inj h]
      · contradiction
  subst next
  cases read cond with
  | none => rfl
  | some b =>
    have same : update (s.cells i) b = Cell.plain b := by cases s.cells i <;> rfl
    by_cases inBounds : pc < limit <;> simp [same, guard, put, inBounds]

#print axioms selected_guard
end BitStore
