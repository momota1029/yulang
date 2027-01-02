/-! One arm up to its first transfer or exit. PCs are relative to the start
    of the scan. A non-branch contributes zero to the forward frontier.
    The run records only PCs, independently of which writes took place. -/
namespace GuardedArm

def frontier (edge : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => max (frontier edge i) (edge i)

theorem below (edge : Nat → Nat) (i t : Nat) (lt : i < t) :
    edge i ≤ frontier edge t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [frontier]
    by_cases h : i = t
    · subst i
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

def walk (next : Nat → Nat) : Nat → Nat → Nat
  | 0, pc => pc
  | steps+1, pc => walk next steps (next pc)

-- Branch outcomes may vary by PC. The scan also covers untaken edges.
-- This assumes successful ordinary steps, and stops before the transfer.
theorem reaches (edge next : Nat → Nat) (start stop : Nat)
    (safe : frontier edge stop ≤ stop)
    (forward : ∀ i, start ≤ i → i < stop →
      i < next i ∧ (next i = i+1 ∨ next i = edge i))
    (pc : Nat) (lo : start ≤ pc) (hi : pc ≤ stop) :
    ∃ steps ≤ stop - pc, walk next steps pc = stop := by
  by_cases done : pc = stop
  · exact ⟨0, Nat.zero_le _, done⟩
  have lt : pc < stop := by omega
  obtain ⟨adv, dest⟩ := forward pc lo lt
  have bounded : next pc ≤ stop := by
    rcases dest with h | h
    · omega
    · rw [h]
      exact Nat.le_trans (below edge pc stop lt) safe
  obtain ⟨n, cost, exit⟩ :=
    reaches edge next start stop safe forward (next pc) (by omega) bounded
  exact ⟨n+1, by omega, exit⟩
termination_by stop - pc

#print axioms below
#print axioms reaches
end GuardedArm
