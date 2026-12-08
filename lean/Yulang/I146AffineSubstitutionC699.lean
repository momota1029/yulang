import Yulang.I146MonomorphicArgumentCounterexampleC699

/-! Independent, conservative source usage test for an actual closure
argument at an ordinary monomorphic lambda binder. One syntactic use
stored in another value is not treated as a single semantic use. -/
namespace Yulang.I146.C699.Local.Monomorphic

open Yulang.I141.C675 (Resolved)

def count (slot : Nat) : Resolved s → Nat
  | .var j => if j = slot then 1 else 0
  | .lam b => count (slot+1) b
  | .letE a b => count slot a + count (slot+1) b
  | .app a b | .pair a b | .record _ a b => count slot a + count slot b
  | .branch a b c => count slot a + count slot b + count slot c
  | .handler _ _ a b c => count slot a + count (slot+1) b + count (slot+2) c
  | .fst a | .snd a | .field _ a | .variant _ a | .boundary _ a | .request _ a => count slot a
  | .lit _ | .emptyRecord => 0
termination_by structural t => t

def stored (slot : Nat) : Resolved s → Bool
  | .lam b => count (slot+1) b != 0
  | .letE a b => count slot a != 0 || stored (slot+1) b
  | .app a b | .pair a b | .record _ a b => stored slot a || stored slot b
  | .branch a b c => stored slot a || stored slot b || stored slot c
  | .handler _ _ a b c => stored slot a || stored (slot+1) b || stored (slot+2) c
  | .fst a | .snd a | .field _ a | .variant _ a | .boundary _ a | .request _ a => stored slot a
  | .var _ | .lit _ | .emptyRecord => false
termination_by structural t => t

def once (slot : Nat) (t : Resolved s) : Bool :=
  decide (count slot t ≤ 1) && !stored slot t

theorem once_iff (slot : Nat) (t : Resolved s) :
    once slot t = true ↔ count slot t ≤ 1 ∧ stored slot t = false := by
  simp [once]

theorem no_affine_capture_lam (slot : Nat) (t : Resolved s)
    (h : once slot (.lam t) = true) : count (slot+1) t = 0 := by
  simpa [stored] using ((once_iff slot (.lam t)).mp h).2

theorem no_affine_capture_let_rhs (slot : Nat) (a b : Resolved s)
    (h : once slot (.letE a b) = true) : count slot a = 0 := by
  have h₁ := ((once_iff slot (.letE a b)).mp h).2
  simpa [stored] using (Bool.or_eq_false_iff.mp h₁).1

theorem once_app_right {i : Nat} {f x : Resolved s} (h : once i (.app f x) = true) :
    once i x = true := by
  obtain ⟨num,no⟩ := (once_iff _ _).mp h
  exact (once_iff _ _).mpr ⟨by change count i f + count i x ≤ 1 at num; omega,
    (Bool.or_eq_false_iff.mp no).2⟩

theorem once_double_direct_false : once 0 twiceBody = false := rfl

def capturedOnce : Resolved 1 :=
  .letE (.lam (.app (.var 1) (.lit .unit)))
    (.pair (.app (.var 0) (.lit .int)) (.app (.var 0) (.lit .bool)))

theorem retained_usage_not_affine :
    count 0 capturedOnce = 1 ∧ once 0 capturedOnce = false := ⟨rfl,rfl⟩

end Yulang.I146.C699.Local.Monomorphic
