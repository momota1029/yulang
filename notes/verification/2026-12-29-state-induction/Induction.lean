import Std

namespace StateInduction

def advance (x d : Int) (n : Nat) := x + n * d

theorem forward (x d : Int) (n : Nat) :
    advance (x+d) d n = advance x d (n+1) := by
  simp only [advance, Int.natCast_succ, Int.add_mul, Int.one_mul]
  omega

theorem finalRead (x d : Int) (n : Nat) :
    advance x d n + d = advance x d (n+1) := by
  simp only [advance, Int.natCast_succ, Int.add_mul, Int.one_mul]
  omega

structure Result where
  reply : Int
  state : Int
  sends : Nat
  deriving DecidableEq

-- A complete nonterminal step changes the control and the handler
-- state independently. Each terminal step includes a final read.
structure Action where
  control : Int
  update : Int
  read : Int
  sends : Nat

variable (test : Int → Bool) (a : Action)

inductive Run : Int → Int → Result → Prop where
  | hit {x s} : test x = true →
      Run x s ⟨s, s+a.read, 1⟩
  | more {x s r} : test x = false →
      Run (x+a.control) (s+a.update) r →
      Run x s {r with sends := a.sends + r.sends}

theorem summarize (x s : Int) (n : Nat)
    (early : ∀ j < n, test (advance x a.control j) = false)
    (stop : test (advance x a.control n) = true) :
    Run test a x s ⟨advance s a.update n, advance s a.update n + a.read, n * a.sends + 1⟩ := by
  induction n generalizing x s with
  | zero =>
    simpa [advance] using (Run.hit (test:=test) (a:=a) (x:=x) (s:=s) (by simpa [advance] using stop))
  | succ n ih =>
    have miss : test x = false := by simpa [advance] using early 0 (by omega)
    have rest : ∀ j < n, test (advance (x+a.control) a.control j) = false := by
      intro j hj
      rw [forward]
      exact early (j+1) (by omega)
    have done := ih (x+a.control) (s+a.update) rest (by rwa [forward])
    have h := Run.more miss done
    rw [forward] at h
    simpa [Nat.succ_mul, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using h

theorem writes (d x : Int) (n : Nat)
    (early : ∀ j < n, test (advance x d j) = false)
    (stop : test (advance x d n) = true) :
    Run test ⟨d,d,0,2⟩ x x ⟨advance x d n, advance x d n, n * 2 + 1⟩ := by
  simpa using summarize test ⟨d,d,0,2⟩ x x n early stop

theorem ticks (d u x s : Int) (n : Nat)
    (early : ∀ j < n, test (advance x d j) = false)
    (stop : test (advance x d n) = true) :
    Run test ⟨d,u,u,1⟩ x s ⟨advance s u n, advance s u (n+1), n+1⟩ := by
  simpa [finalRead] using summarize test ⟨d,u,u,1⟩ x s n early stop

#print axioms forward
#print axioms summarize
#print axioms writes
#print axioms ticks
end StateInduction
