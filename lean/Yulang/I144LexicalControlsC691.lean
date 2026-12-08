import Yulang.I144GroundEvidenceC691

namespace Yulang.I144.C691.DirectGround
open C690.Fragment (Program F)
open C690.Interface (Typed)
open C691.Boundary
open CommonEffectRequestGeneration (Computation)

theorem lexical_single_result : (Lexical.candidate lexical).results.length = 1 := by rfl

theorem lexical_candidate_principal :
    ∃ a ∈ (Lexical.candidate lexical).results, ∀ v out, Typed lexical v out ↔ a.Up v out := by
  cases h : (Lexical.candidate lexical).results with
  | nil =>
    have impossible := lexical_single_result
    rw [h] at impossible
    contradiction
  | cons a as =>
    have size := lexical_single_result
    rw [h] at size
    have empty : as = [] := List.length_eq_zero_iff.mp (Nat.succ.inj size)
    subst as
    exact ⟨a,by simp,singleton_principal _ a h lexical_candidate_exact⟩

end Yulang.I144.C691.DirectGround
