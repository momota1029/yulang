import Yulang.I143UpperBridge679
import Yulang.I143ComputationUpper679
import Yulang.I143DeadChoices679
import Yulang.I143CapturedBounds679
import Yulang.I143CombinedResume679

namespace Yulang.I143.C679.LateRoute
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation Declaration)
open Core.PresenceGeneration (TyTerm)
open Yulang.I142.C677 (Input infer)
open Yulang.I141.C675 (Resolved)
open CommonEffectClauseNormalisation (normalise)
variable {s : Nat} {α : Type}

def prepare [DecidableEq α] (r : Formula s α) : Formula s α :=
  UpperBridge.linked (ComputationUpper.pass (CapturedBounds.pass (DeadChoices.pass r)))

theorem exact_models [DecidableEq α] (r : Formula s α) (e : α → Computation) :
    (prepare r).Holds e ↔ r.Holds e :=
  (UpperBridge.linked_exact _ e).trans ((ComputationUpper.pass_exact _ e).trans
    ((CapturedBounds.pass_exact _ e).trans (DeadChoices.pass_exact _ e)))

private def t : TyTerm (Empty ⊕ Fin 1) := .var (.inr 0)
private def ar {β : Type} (a b : TyTerm β) : TyTerm β := .arrow a .empty b .empty
private def related : Declaration Empty := ⟨1,31,[],t,ar (ar t t) t⟩
private def knownUpper : TyTerm Empty := ar (ar (ar .bottom .top) .bottom) (.base .unit)
private def explicit : Input 1 := ⟨[related],[⟨ar knownUpper (.base .bool),[]⟩],
  .app (.var 0) (.handler .all 0 (.lit .unit) (.lam (.lit .unit)) (.var 1))⟩

/-- The full application still has a structural-bound propagation gap.
Do not claim the positive isolated upper-comparison test covers this AST. -/
def stillDeferred : Bool :=
  match (infer explicit).residual with
  | none => false
  | some raw => (normalise (prepare (MultiRigidTrial.prepare raw))).isNone

#guard stillDeferred

open CommonEffectRecursiveSource (Typing Binding)
open Core.PresenceGeneration (Comp)
open LetEta (pure comp_refl)
open Yulang.I142.C677 (Declarative)
open NoFiniteProbes (varying outerWith edge)

private def sig := CommonEffectDeclarationInterpretation.interpret Empty.elim related
private def unitTy : Common.Ty := .base .unit
private def boolTy : Common.Ty := .base .bool
private def acceptType : Common.Ty :=
  Common.arrow (Common.arrow (edge .bottom .top) Common.rowEmpty .bottom Common.rowEmpty)
    Common.rowEmpty unitTy Common.rowEmpty
private def fnType : Common.Ty := edge acceptType boolTy
private def returned : Common.Ty := edge .top unitTy

private theorem k_below (localType : Common.Ty) :
    Common.Subtype (outerWith Common.rowEmpty Common.rowEmpty unitTy localType) acceptType :=
  (StructuredUpper.structured _ _ _ _ _ _ _ _ _ _).mpr
    ⟨Common.subtype_refl _,Common.subtype_refl _,Common.rowLe_refl _,
      Common.rowLe_refl _,Common.subtype_refl _,Common.rowLe_refl _⟩ localType

private theorem handled_at_bound :
    Typing (scopes := 1) [sig] [.mono (pure fnType)]
      (.handler .all 0 (.lit .unit) (.lam (.lit .unit)) (.var 1)) (pure acceptType) := by
  let continuation (ls : Fin sig.locals → Common.Ty) :=
    Comp.arrow Common.model (pure (sig.output ls)) (pure unitTy)
  refine .handler (signature := sig) (input := pure unitTy) (returned := pure returned)
    (operated := fun ls => pure (continuation ls)) rfl rfl
    (.lit (comp_refl _)) (.lam (a := pure .top) (b := pure unitTy)
      (.lit (comp_refl _)) (comp_refl _)) ?_ ?_ ?_
  · intro ls
    exact .var rfl (.mono (comp_refl _))
  · intro ls
    let a := ls ⟨0,by decide⟩
    apply (CommonEffectUniversalArms.union_le_iff _ _ _).mpr
    exact ⟨Common.subtype_trans
      (ArrowJoin.arrow_mono _ _ (CommonEffectTypeNormalisation.subtype_top _) (Common.subtype_refl _))
      (k_below a),k_below a⟩
  · intro ls o h
    rcases h with closed | l | r
    · obtain ⟨_,empty,_⟩ := closed.1
    · exact l.elim
    · exact r.elim

/-- The real annotated application is independently typable. Failure to
get a normalized residual on it is not an impossible annotation. -/
theorem annotated_typed : Declarative explicit (pure boolTy) := by
  change Typing [sig] [.mono (pure fnType)]
    (.app (.var 0) (.handler .all 0 (.lit .unit) (.lam (.lit .unit)) (.var 1))) (pure boolTy)
  refine .app (a := pure acceptType) (b := pure boolTy) (ef := Common.rowEmpty)
    (.var rfl (.mono (comp_refl _))) handled_at_bound ?_
  exact ⟨Common.subtype_refl _, fun _ h => h.elim False.elim False.elim⟩

end Yulang.I143.C679.LateRoute

#print axioms Yulang.I143.C679.DeadChoices.pass_exact
#print axioms Yulang.I143.C679.CapturedBounds.factor_exact
#print axioms Yulang.I143.C679.CapturedBounds.pass_exact
#print axioms Yulang.I143.C679.ComputationUpper.exact_slot
#print axioms Yulang.I143.C679.ComputationUpper.pass_exact
#print axioms Yulang.I143.C679.LateRoute.exact_models

#print axioms Yulang.I143.C679.LateRoute.annotated_typed
