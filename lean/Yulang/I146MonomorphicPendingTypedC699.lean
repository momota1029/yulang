import Yulang.I146MonomorphicClosureRunnerC699

/-! The guarded negative is negative only for the spurious precise pair.
The same real source does have a broader monomorphic result, so the
missing display must not be turned into a type error. -/
namespace Yulang.I146.C699.Local.Monomorphic
open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I142.C677 (Declarative)
open Yulang.I145.C697.Arrow (fnValue)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I144.C690.Fragment (Program)
open Common (rowEmpty)
open Yulang.CommonEffectUniversalArms (union_le_iff)

def joinedBase : Computation := (.union (.base .int) (.base .bool),rowEmpty)
def sharedIdentity : Computation := fnValue joinedBase joinedBase rowEmpty
def widenedPair : Computation := (Common.pair joinedBase.1 joinedBase.1,rowEmpty)
def unitFunction : Computation := fnValue (scalar .unit) (scalar .unit) rowEmpty

theorem monomorphic_uses_one_widened_pair (Γ : List (Binding 1)) :
    Typing [] Γ (.app twice.embed ident.embed) widenedPair := by
  have widened :=
    (union_le_iff (.base .int) (.base .bool) joinedBase.1).mp
      (Common.subtype_refl joinedBase.1)
  have call (tag : Inference.Base) (fits : Common.Subtype (.base tag) joinedBase.1) :
    Typing [] (.mono sharedIdentity :: Γ) (.app (.var 0) (.lit tag)) joinedBase :=
    .app (a := joinedBase) (b := joinedBase) (ef := rowEmpty)
      (.var rfl (.mono (comp_refl _))) (.lit ⟨fits,Common.rowLe_refl _⟩)
      ⟨Common.subtype_refl _,fun _ nope => nope.elim False.elim False.elim⟩
  have two : Typing [] Γ twice.embed (fnValue sharedIdentity widenedPair rowEmpty) :=
    .lam (b := widenedPair) (.pair (call .int widened.1) (call .bool widened.2)
      ⟨Common.subtype_refl _,fun _ nope => nope.elim False.elim False.elim⟩) (comp_refl _)
  have once : Typing [] Γ ident.embed sharedIdentity :=
    .lam (.var rfl (.mono (comp_refl _))) (comp_refl _)
  exact .app two once ⟨Common.subtype_refl _,fun _ nope => nope.elim False.elim False.elim⟩

theorem repaired_source_is_not_rejected :
    (∃ out, Declarative bad out) ∧ restrictedDisplay (Program.ground (n := 1) bad) = none := by
  refine ⟨?_,rfl⟩
  let ret : Computation := (Common.pair widenedPair.1 (scalar .unit).1,rowEmpty)
  refine ⟨fnValue unitFunction ret rowEmpty,?_⟩
  change Typing [] [] (.lam (.pair (.app twice.embed ident.embed) (.app (.var 0) (.lit .unit))))
    (fnValue unitFunction ret rowEmpty)
  have other : Typing (scopes := 1) [] [.mono unitFunction] (.app (.var 0) (.lit .unit)) (scalar .unit) :=
    .app (.var rfl (.mono (comp_refl _))) (.lit (comp_refl _))
      ⟨Common.subtype_refl _,fun _ nope => nope.elim False.elim False.elim⟩
  exact .lam (b := ret) (.pair (monomorphic_uses_one_widened_pair [.mono unitFunction]) other
    ⟨Common.subtype_refl _,fun _ nope => nope.elim False.elim False.elim⟩) (comp_refl _)

end Yulang.I146.C699.Local.Monomorphic
