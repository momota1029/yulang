import Yulang.GeneralDeclarativeI65I74G07PreparedSourceBinding510

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralDeclarations (DeclarationChecked Clause)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarativeSourceEmission322 (Names inputs useArg useOutput demand)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessNativePreparation360 (context)
open GeneralDeclarativeWitnessCompiler350 (portNames)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeProducedNames325 (exact_input enters_normal)

def preparedBodyFrame510 {p i key layout} (a : AnchoredPreparedInput510 p i key layout) :
    AuthoredBodyFrame393 p.old.state.core p.old.root :=
  frameAtSource395 (List.mem_of_getElem? a.original.1) key.sourceOrdinal a.original.2.2
    (actualPreparedPlacement510 a.prior) (captureFromBindingRow510 a.bindings.row)

private theorem args_congr_at_actual_variables510 (left right : Names) (fallback : Nat → Capture)
    (i : Nat) (ps : List Pattern)
    (agrees : ∀ pat ∈ ps, ∀ n, normalize pat = .var n → left.input n = right.input n) :
    inputs left fallback i ps = inputs right fallback i ps := by
  induction ps generalizing i with
  | nil => rfl
  | cons pat ps ih =>
    have atHead : useArg left (fallback i) pat = useArg right (fallback i) pat := by
      cases h : normalize pat with
      | var n => simpa [useArg,h] using agrees pat List.mem_cons_self n h
      | app _ _ | variant _ _ | join _ _ | record _ _ _ => simp [useArg,h]
    have tail := ih (i+1) (fun p hp n h => agrees p (List.mem_cons_of_mem _ hp) n h)
    simp only [inputs,atHead,tail]

theorem actual_prepared_where_demands_are_reconstructed_without_readdressing510 {p i key layout}
    (a : AnchoredPreparedInput510 p i key layout)
    (checked : DeclarationChecked (authoredRegistry p.old.state.core.current).constructors
      (authoredRegistry p.old.state.core.current).roles a.prior.impl) :
    (preparedBodyFrame510 a).clauses.map LiteralWhereEntry.demand = a.prior.kids := by
  let f := preparedBodyFrame510 a
  let ctx := context p.old.state.core.current.environment p.old.root.demand a.prior.impl layout
  let oldNames := portNames ctx a.prior.ports
  have oldInput (n : Nat) (lexical : n ∈ a.prior.impl.inputNames) :
      f.names.input n = oldNames.input n :=
    (exact_input checked lexical).trans (exact_prepared_binding_capture_retains_all_original_coordinate_values510 a n lexical)
  simp only [AuthoredBodyFrame393.clauses,List.map_map,Function.comp_def,
    GeneralDeclarativeWitnessNativePreparation360.Prepared.kids,GeneralDeclarativeEmissionForest322.children]
  change (a.prior.impl.requirements.map fun cl => (f.whereFor cl).demand) =
    (a.prior.impl.requirements.map fun cl =>
      demand a.prior.impl cl oldNames (f.placement.compound cl) (f.placement.targets cl))
  apply List.map_congr_left
  intro cl atClause
  have fixed := args_congr_at_actual_variables510 f.names oldNames (f.placement.compound cl) 0 cl.arguments
    (fun pat inRow n eq => oldInput n (checked.scope.1 cl atClause n (enters_normal inRow eq)))
  change (⟨cl.role,inputs f.names (f.placement.compound cl) 0 cl.arguments,
    cl.outputs.map (useOutput a.prior.impl f.names (f.placement.targets cl))⟩ : GeneralDeclarativeDemand320.Demand) =
    ⟨cl.role,inputs oldNames (f.placement.compound cl) 0 cl.arguments,
    cl.outputs.map (useOutput a.prior.impl oldNames (f.placement.targets cl))⟩
  rw [fixed]
  congr 1

theorem actual_prepared_where_occurrences_and_whole_demands_are_kept510 {p i key layout}
    (a : AnchoredPreparedInput510 p i key layout)
    (checked : DeclarationChecked (authoredRegistry p.old.state.core.current).constructors
      (authoredRegistry p.old.state.core.current).roles a.prior.impl) :
    frameWhereKids400 (preparedBodyFrame510 a) = GeneralDeclarativeI65.children p.old.root a.prior.kids :=
  congrArg (GeneralDeclarativeI65.children p.old.root)
    (actual_prepared_where_demands_are_reconstructed_without_readdressing510 a checked)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
