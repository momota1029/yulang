import Yulang.I146NormalizedGroundReadbackC699
import Yulang.I146MonomorphicPendingTypedC699

/-! A retained local closure can pass its own formal to a captured
callee. A source derivation exists even though the current display
does not admit such outward transmission of a local value term. -/
namespace Yulang.I146.C699.Local.Lexical

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I142.C677 (Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I145.C697.Arrow (fnValue)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I146.C699.Local (u outerDependent)
open Common (rowEmpty)

def callbackUnit : Computation := fnValue u u rowEmpty
def outerDependentPair : Computation := (Common.pair callbackUnit.1 u.1,rowEmpty)

theorem retained_capture_has_source_type :
    Declarative outerDependent (fnValue callbackUnit outerDependentPair rowEmpty) := by
  change Typing [] [] (.lam (.pair (.lam (.app (.var 1) (.var 0))) (.app (.var 0) (.lit .unit))))
    (fnValue callbackUnit outerDependentPair rowEmpty)
  have left : Typing (scopes := 1) [] [.mono callbackUnit]
      (.lam (.app (.var 1) (.var 0))) callbackUnit :=
    .lam (a := u) (b := u)
      (.app (a := u) (b := u) (ef := rowEmpty)
        (.var rfl (.mono (comp_refl callbackUnit))) (.var rfl (.mono (comp_refl u)))
        ⟨Common.subtype_refl _,fun _ h => h.elim False.elim False.elim⟩)
      (comp_refl _)
  have right : Typing (scopes := 1) [] [.mono callbackUnit] (.app (.var 0) (.lit .unit)) u :=
    .app (a := u) (b := u) (ef := rowEmpty)
      (.var rfl (.mono (comp_refl callbackUnit))) (.lit (comp_refl u))
      ⟨Common.subtype_refl _,fun _ h => h.elim False.elim False.elim⟩
  exact .lam (a := callbackUnit) (b := outerDependentPair) (.pair left right
    ⟨Common.subtype_refl _,fun _ h => h.elim False.elim False.elim⟩) (comp_refl _)

theorem retained_capture_is_pending :
    (∃ out, Declarative outerDependent out) ∧
      normalizedDisplay (Program.ground (n := 1) outerDependent) = none :=
  ⟨⟨_,retained_capture_has_source_type⟩,rfl⟩

end Yulang.I146.C699.Local.Lexical
