import Yulang.I146CovariantSeedReadbackC699
import Yulang.I146MonomorphicPendingTypedC699

/-! The safe bare-seed gate is neither a type rejection nor a claim
that arbitrary compound computations are positive in their input. -/
namespace Yulang.I146.C699.Local.Seed.Covariant

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I142.C677 (Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C699.Local (u)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I143.C679.LetEta (comp_refl)
open Common (rowEmpty)

def pairU (c : Computation) : Computation := (Common.pair c.1 u.1,rowEmpty)
def sourceArg : Computation := fnValue u u rowEmpty
def captureForPair : Computation := (.inter (fnValue (pairU sourceArg) u rowEmpty).1 sourceArg.1,rowEmpty)
def compoundResult : Computation :=
  (Common.pair (fnValue sourceArg (pairU u) rowEmpty).1 u.1,rowEmpty)

theorem compound_source_is_typable :
    Declarative passedCompound (fnValue captureForPair compoundResult rowEmpty) := by
  change Typing [] [] (.lam (.pair (.lam (.pair (.app (.var 0) (.lit .unit))
    (.app (.var 1) (.pair (.var 0) (.lit .unit))))) (.app (.var 0) (.lit .unit))))
    (fnValue captureForPair compoundResult rowEmpty)
  have hit : Common.Subtype captureForPair.1 (fnValue (pairU sourceArg) u rowEmpty).1 :=
    Yulang.I145.C697.Clamp.upper_left _ _
  have unitHit : Common.Subtype captureForPair.1 sourceArg.1 :=
    Yulang.I145.C697.Clamp.upper_right _ _
  have weakenRow : Common.rowLe (Common.rowJoin rowEmpty rowEmpty) rowEmpty :=
    fun _ h => h.elim False.elim False.elim
  have pairArg : Typing (scopes := 1) [] [.mono sourceArg,.mono captureForPair]
      (.pair (.var 0) (.lit .unit)) (pairU sourceArg) :=
    .pair (.var rfl (.mono (comp_refl _))) (.lit (comp_refl _)) ⟨Common.subtype_refl _,weakenRow⟩
  have callArg : Typing (scopes := 1) [] [.mono sourceArg,.mono captureForPair]
      (.app (.var 0) (.lit .unit)) u :=
    .app (a := u) (b := u) (ef := rowEmpty)
      (.var rfl (.mono (comp_refl sourceArg))) (.lit (comp_refl _)) ⟨Common.subtype_refl _,weakenRow⟩
  have callCapture : Typing (scopes := 1) [] [.mono sourceArg,.mono captureForPair]
      (.app (.var 1) (.pair (.var 0) (.lit .unit))) u :=
    .app (a := pairU sourceArg) (b := u) (ef := rowEmpty)
      (.var rfl (.mono ⟨hit,Common.rowLe_refl _⟩)) pairArg ⟨Common.subtype_refl _,weakenRow⟩
  have keep : Typing (scopes := 1) [] [.mono captureForPair]
      (.lam (.pair (.app (.var 0) (.lit .unit)) (.app (.var 1) (.pair (.var 0) (.lit .unit)))))
      (fnValue sourceArg (pairU u) rowEmpty) :=
    .lam (b := pairU u) (.pair callArg callCapture ⟨Common.subtype_refl _,weakenRow⟩) (comp_refl _)
  have alongside : Typing (scopes := 1) [] [.mono captureForPair] (.app (.var 0) (.lit .unit)) u :=
    .app (a := u) (b := u) (ef := rowEmpty)
      (.var rfl (.mono ⟨unitHit,Common.rowLe_refl _⟩)) (.lit (comp_refl _)) ⟨Common.subtype_refl _,weakenRow⟩
  exact .lam (b := compoundResult) (.pair keep alongside ⟨Common.subtype_refl _,weakenRow⟩) (comp_refl _)

theorem typable_compound_does_not_yet_have_a_display :
    (∃ out, Declarative passedCompound out) ∧
      covariantDisplay (Program.ground (n := 1) passedCompound) = none :=
  ⟨⟨_,compound_source_is_typable⟩,compound_occurrence_not_treated_as_direct⟩

def rawUnion : Computation := (.union (.base .int) (.base .bool),rowEmpty)
def narrowInt : Computation := (.base .int,rowEmpty)
def negateDomain (x : Computation) := fnValue x u rowEmpty

theorem not_all_outward_contexts_are_covariant :
    Comp.le Common.model narrowInt rawUnion ∧
    ¬ Comp.le Common.model (negateDomain narrowInt) (negateDomain rawUnion) := by
  have containment := (Yulang.CommonEffectUniversalArms.union_le_iff
    (.base .int) (.base .bool) rawUnion.1).mp (Common.subtype_refl _)
  refine ⟨⟨containment.1,Common.rowLe_refl _⟩,?_⟩
  intro wrong
  have reversed := (arrow_le _ _ _ _ _ _).mp wrong
  have impossible : Common.Subtype (.base .bool) (.base .int) :=
    Common.subtype_trans containment.2 reversed.1.1
  cases (CommonRigidHeadInspection.base_iff _ _).mp impossible

end Yulang.I146.C699.Local.Seed.Covariant
