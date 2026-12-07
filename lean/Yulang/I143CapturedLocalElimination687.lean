import Yulang.I143CapturedBothComparison687

/-! Local elimination is justified when one local has only the known
lower inclusion for the call. The captured row is never existentially
copied. Sharing the two locals would change the checked result set. -/
namespace Yulang.I143.C687.CapturedLocalElimination
open Common (Row rowLe rowJoin)
open CommonEffectRecursiveSource (Typing Binding)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open CapturedBoth
open CapturedBothComparison (runBody run_result no_shared_fresh rawFlip flip_present)
open C680.FreeAxisFamily (row)

def prior (captured expected : Row) (out : Computation) : Prop :=
  ∃ fresh : Row, rowLe expected fresh ∧
    Typing signatures (.mono (thunk fresh) :: outerEnv captured) runBody out

theorem local_exact (captured expected : Row) (out : Computation) :
    prior captured expected out ↔ Comp.le Common.model (runResult captured expected) out := by
  constructor
  · rintro ⟨fresh,inc,typed⟩
    have upper := (run_result captured fresh out).mp typed
    exact ⟨upper.1,fun p hit => upper.2 p (hit.elim Or.inl (fun h => Or.inr (inc p h)))⟩
  · intro bound
    exact ⟨expected,Common.rowLe_refl _,(run_result captured expected out).mpr bound⟩

def joint (captured l r : Row) (first second : Computation) : Prop :=
  ∃ freshL freshR : Row, rowLe l freshL ∧ rowLe r freshR ∧
    Typing signatures (.mono (thunk freshL) :: outerEnv captured) runBody first ∧
    Typing signatures (.mono (thunk freshR) :: outerEnv captured) runBody second

theorem outer_exact (captured l r : Row) (first second : Computation) :
    joint captured l r first second ↔
      Comp.le Common.model (runResult captured l) first ∧ Comp.le Common.model (runResult captured r) second := by
  constructor
  · rintro ⟨f,g,lef,rig,readLeft,readRight⟩
    exact ⟨(local_exact _ _ _).mp ⟨f,lef,readLeft⟩,(local_exact _ _ _).mp ⟨g,rig,readRight⟩⟩
  · rintro ⟨left,right⟩
    obtain ⟨f,lf,handleF⟩ := (local_exact _ _ _).mpr left
    obtain ⟨g,rg,handleG⟩ := (local_exact _ _ _).mpr right
    exact ⟨f,g,lf,rg,handleF,handleG⟩

def wronglyShared (captured l r : Row) (first second : Computation) : Prop :=
  ∃ only : Row, rowLe l only ∧ rowLe r only ∧
    Typing signatures (.mono (thunk only) :: outerEnv captured) runBody first ∧
    Typing signatures (.mono (thunk only) :: outerEnv captured) runBody second

theorem sharing_loses (captured : Row) (no : ¬ captured rawFlip) :
    joint captured (row flip) (row other) (runResult captured (row flip)) (runResult captured (row other)) ∧
    ¬ wronglyShared captured (row flip) (row other) (runResult captured (row flip)) (runResult captured (row other)) := by
  refine ⟨(outer_exact _ _ _ _ _).mpr ⟨C679.LetEta.comp_refl _,C679.LetEta.comp_refl _⟩,?_⟩
  rintro ⟨broken,first,second,left,right⟩
  have bounds := (run_result captured broken _).mp right
  have endSeen := bounds.2 rawFlip (Or.inr (first rawFlip flip_present))
  exact endSeen.elim no (CapturedBothComparison.no_wrong_key other rawFlip (by decide))

end Yulang.I143.C687.CapturedLocalElimination
