import Fresh.IntervalPairBuild

/-! A solution bounds every chain of projections by strict descent
    in an actual finite type. Projection never relies on a guessed
    depth or on the order of the bounds. -/
namespace Fresh.Interval.Rigid.Pair
open Refine Small

variable {v : Labels} {g : Graph} {ρ : Assignment} {s : Span} {x : Input} {t : Task}

theorem restrict (fit : Fits v ρ g s x) (m : t ∈ tasks s) :
    Fits v ρ g (fragment t) x := by
  obtain ⟨l,u⟩ := fragments m
  exact ⟨fun a h => fit.1 a (l h),fun a h =>
    fit.2 a (by rw [show a = t.2 from List.mem_singleton.mp h]; exact u)⟩

theorem finite (sat : Sat v g.edges ρ) (fit : Fits v ρ g s x) {n : Nat} (le : sizeOf x < n) :
    Bounded v g n s := by
  induction n generalizing s x with
  | zero => exact False.elim (Nat.not_lt_zero _ le)
  | succ n ih =>
    intro t m u mem
    have f := restrict fit m
    have high : t.2 ∈ (fragment t).hi := .head _
    obtain ⟨same,live⟩ := f.weak.upper high
    have down {y : Input} (lt : sizeOf y < sizeOf x) {r}
        (ok : Fits v ρ g r y) (p : u ∈ tasks r) : Short v g n u :=
      ih ok (by omega) _ p
    have step := f.step sat live
    cases e : t.2 <;> cases x <;> simp [next,e,tag,head] at mem same live
    · rename_i k a l z
      subst l
      cases inv : v k
      · rw [ite_eq_right (by simp [inv])] at mem
        exact down (by simp [out]; omega) step.1 mem
      · rw [ite_eq_left inv] at mem
        have eq := f.fixed inv high
        rw [e,I.read,Input.field.injEq] at eq
        have ok := root sat a
        rw [eq.2] at ok
        exact down (by simp; omega) ok mem
    · exact mem.elim (down (by simp [arg]; omega) step.2) (down (by simp [out]; omega) step.1)

end Fresh.Interval.Rigid.Pair
