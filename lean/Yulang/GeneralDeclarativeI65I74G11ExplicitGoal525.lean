import Yulang.GeneralDeclarativeI65I74G08LiteralBodyRead518
import Yulang.GeneralDeclarativeI65I74StructuralWhereAssociatedEntry432

namespace Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525

open GeneralDeclarativeI65 (AuthoredBodyFrame393 NamedMixedOutput401 evaluateMixedRhs401 sourceRead401)
open GeneralDeclarations (Equation)
open GeneralDictionaryAssociatedProvenance (Body)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open RetainedFull445 (FullProblem)
open ResidualScope508 (appendExactRows509 decodeRowWrite509)

def ExactExplicitRows525 {p : FullProblem} (f : AuthoredBodyFrame393 p.old.state.core p.old.root)
    (rows : List (RetainedEquation p.old.state)) : Prop :=
  ∃ out : ∀ i : Fin p.old.root.demand.outputs.length, NamedMixedOutput401 p.old.state.b6 f i,
    (∀ i, ∃ eq : Equation, (out i).body = .explicit eq) ∧
    rows = List.ofFn (fun i => ⟨p.old.root,f,i,out i⟩)

def OriginalExplicitMeaning525 {p : FullProblem} (f : AuthoredBodyFrame393 p.old.state.core p.old.root)
    (rows : List (RetainedEquation p.old.state)) : Prop :=
  rows.length = p.old.root.demand.outputs.length ∧
  ∀ i : Fin p.old.root.demand.outputs.length,
    ∃ (out : NamedMixedOutput401 p.old.state.b6 f i) (eq : Equation),
      out.body = .explicit eq ∧ eq ∈ f.decl.associated ∧
      rows[i.val]? = some ⟨p.old.root,f,i,out⟩ ∧
      (rows.map decodeRowWrite509)[i.val]? =
        some ⟨p.old.root.occurrence,f.ordinal,i.val,p.old.root.demand.outputs[i],
          .explicit eq,Check408.encodeRhs out.rhs⟩ ∧
      ∀ m : I72.Model, ∃ ty,
        out.receipt.actualEquation m = some (p.old.root.demand.outputs[i].target,ty) ∧
        evaluateMixedRhs401 (sourceRead401 m (f.slots out.body)) out.plan = some ty

/-- Fixed statement for the explicit B6 output slice. Selection and the
original typed atlas are inputs. Defaults and atlas inference are not asserted. -/
def G11Goal : Prop :=
  ∀ (p : FullProblem) (f : AuthoredBodyFrame393 p.old.state.core p.old.root), f.decl.Identified →
    ∃ (produce : Option (List (RetainedEquation p.old.state))) (check : List Check408.Write → Bool),
      (∀ rows, produce = some rows ↔ ExactExplicitRows525 f rows) ∧
      (∀ writes, check writes = true ↔ ∃ rows, ExactExplicitRows525 f rows ∧ writes = rows.map decodeRowWrite509) ∧
      (∀ rows, ExactExplicitRows525 f rows → OriginalExplicitMeaning525 f rows) ∧
      (∀ rows, ExactExplicitRows525 f rows → ∀ m : I72.Model,
        FitsFull (appendExactRows509 p rows).state m ↔
          FitsFull p.state m ∧ ∀ row ∈ rows, row.Means m)

end Yulang.GeneralDeclarativeI65.I72.OriginalExplicit525
