import Yulang.I144AliasValidationControlsC692

/-! None of the new operational layers introduce an untyped verdict.
The existing rejection proof lifts without a source membership assumption. -/
namespace Yulang.I144.C692.AliasRejection
open C690.Fragment (Program)
open C690.Interface (Typed)

def residualRejected {i : Program s n} : FamilyReplay.Outcome i → Bool
  | .inherited old => old.isRejected
  | .residual _ _ => false

def rejected {i : Program s n} : AliasEntry.Outcome i → Bool
  | .inherited old => residualRejected old
  | .symbolic _ _ => false

theorem residual_reject_safe (i : Program s n) (o : FamilyReplay.Outcome i)
    (no : residualRejected o = true) : ∀ v out, ¬ Typed i v out := by
  cases o with
  | inherited p => exact Escape.reject_safe i p no
  | residual => contradiction

theorem reject_safe (i : Program s n) (o : AliasEntry.Outcome i)
    (no : rejected o = true) : ∀ v out, ¬ Typed i v out := by
  cases o with
  | inherited p => exact residual_reject_safe i p no
  | symbolic => contradiction

theorem actual_rejection_sound (i : Program s n) (no : rejected (AliasEntry.candidate i) = true) :
    ∀ v out, ¬ Typed i v out := reject_safe i _ no

theorem unrelated_select_keeps_pending {i : Yulang.I143.C689.SymbolicEntry.Input n}
    (p : FamilyResidual.Packet i)
    (notCompiled : AliasEntry.compile i.table i.ast = none) :
    AliasEntry.resume (s := s) i (.residual i p) = .inherited (.residual i p) ∧
      rejected (AliasEntry.resume (s := s) i (.residual i p)) = false := by
  have h := AliasEntry.missing_keeps_residual (s := s) i p notCompiled
  exact ⟨h,congrArg rejected h⟩

end Yulang.I144.C692.AliasRejection
