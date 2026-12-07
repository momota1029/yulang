import Yulang.I143CapturedBoth687

/-! At each known argument row the actual body of run has an exact
minimum. A single local row shared across the two uses cannot produce
both selected results when neither local head is in the capture. -/
namespace Yulang.I143.C687.CapturedBothComparison
open Common (Row Ty rowLe rowJoin rowEmpty)
open CommonEffectRecursiveSource (Expr Binding Typing)
open C679.LetEta (pure comp_refl)
open C679.PurePairLet (mono_var)
open C680.FreeAxisFamily (row)
open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CapturedBoth (unit signatures thunk runResult runAST outerEnv pairUnit flip other)

theorem apply_exact {Γ : List (Binding 1)} {i : Nat} (r : Row) (out : Computation)
    (h : Γ[i]? = some (.mono (thunk r))) :
    Typing signatures Γ (.app (.var i) (.lit .unit)) out ↔ Comp.le Common.model (unit,r) out := by
  constructor
  · intro typed
    cases typed with
    | app f x bounds =>
      have function := (mono_var h).mp f
      have parts := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp function.1
      exact ⟨Common.subtype_trans parts.2.2.1 bounds.1,
        fun p h => bounds.2 p (Or.inr (parts.2.2.2 p h))⟩
  · intro inequalities
    refine .app (a := pure unit) (b := (unit,r)) (ef := rowEmpty)
      (.var h (.mono (comp_refl _))) (.lit (comp_refl _)) ?_
    exact ⟨inequalities.1,fun p h => h.elim False.elim (inequalities.2 p)⟩

def runBody : Expr 1 := .pair (.app (.var 1) (.lit .unit)) (.app (.var 0) (.lit .unit))

theorem run_result (captured fresh : Row) (out : Computation) :
    Typing signatures (.mono (thunk fresh) :: outerEnv captured) runBody out ↔
      Comp.le Common.model (runResult captured fresh) out := by
  constructor
  · intro h
    change Typing signatures (.mono (thunk fresh) :: outerEnv captured)
      (.pair (.app (.var 1) (.lit .unit)) (.app (.var 0) (.lit .unit))) out at h
    cases h with
    | pair f g result =>
      have low := (apply_exact (i := 1) captured _ rfl).mp f
      have high := (apply_exact (i := 0) fresh _ rfl).mp g
      have two := (Common.common_pair_iff _ _ _ _).mpr ⟨low.1,high.1⟩
      exact ⟨Common.subtype_trans two result.1,fun p a =>
        a.elim (fun b => result.2 p (Or.inl (low.2 p b))) (fun b => result.2 p (Or.inr (high.2 p b)))⟩
  · intro h
    exact .pair (CapturedBoth.unit_apply captured rfl) (CapturedBoth.unit_apply fresh rfl) h

def rawFlip : Common.Occurrence := (flip,[0])
def rawOther : Common.Occurrence := (other,[0])

theorem flip_present : row flip rawFlip :=
  ⟨Directed.raw (n := 1) flip,List.mem_cons_self,rfl⟩
theorem other_present : row other rawOther :=
  ⟨Directed.raw (n := 1) other,List.mem_cons_self,rfl⟩

theorem no_wrong_key (k : Nat) (p : Common.Occurrence) (different : p.1 ≠ k) : ¬ row k p :=
  fun yes => different (C686.RowKeyCut.head_key 1 k p yes)

theorem no_shared_fresh (captured : Row) (missing : ¬ captured rawFlip) :
    ¬ ∃ fresh : Row,
      (runResult captured fresh).2 = (runResult captured (row flip)).2 ∧
        (runResult captured fresh).2 = (runResult captured (row other)).2 := by
  rintro ⟨fresh,e1,e2⟩
  have belongs : (runResult captured (row flip)).2 rawFlip := Or.inr flip_present
  have both : (runResult captured (row other)).2 rawFlip := (e1.symm.trans e2) ▸ belongs
  exact both.elim missing (no_wrong_key other rawFlip (by decide))

theorem exact_shared_and_distinct (captured : Row)
    (nFlip : ¬ captured rawFlip) (nOther : ¬ captured rawOther) :
    (runResult captured (row flip)).2 rawFlip ∧ ¬ (runResult captured (row other)).2 rawFlip ∧
      (runResult captured (row other)).2 rawOther ∧ ¬ (runResult captured (row flip)).2 rawOther :=
  ⟨Or.inr flip_present,fun h => h.elim nFlip (no_wrong_key other rawFlip (by decide)),
    Or.inr other_present,fun h => h.elim nOther (no_wrong_key flip rawOther (by decide))⟩

end Yulang.I143.C687.CapturedBothComparison
