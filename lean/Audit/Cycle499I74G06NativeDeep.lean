import Yulang.GeneralDeclarativeI65I74G06NativeDeepExact499
import Yulang.GeneralDeclarativeI65I74RefPositionSource441

set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeI65
open GeneralDeclarativeWitnessSparseVariance357 (Source compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeDemand320 (Demand)
open CommonRecursiveNominalIntervals (Endpoint Argument)
open Core.PresenceGeneration (TyTerm RowTerm)
open PresenceNormalForm (Atom)
open CommonNominalFullCarrier (subtype_refl)
open RefPositions441 (layout rowCov valueInv)

private def nativeAuthoredModes : Source 3 1 1 :=
  ⟨[⟨9,[(.row,1),(.value,0)]⟩],
    fun i => match i.val with
    | 0 => .arrow (.inl 1) .empty (.inl 2) (.var 0)
    | 1 => .arrow (.inr 0) .empty (.inr 0) .empty
    | _ => .base .unit,
    fun p => if p.val = 1 then 0 else 1⟩

private def sourcePattern : GeneralDeclarationPatterns.Pattern := .app 9 [.var 6,.var 8]
private def nativeBody : Declaration := ⟨81,7,[sourcePattern],[],[],[]⟩
private def nativeSurface : InputBundle :=
  let rows : List Row := [⟨9,some ⟨[.row,.type],9⟩,.unclassified⟩]
  ⟨⟨.absent,rows⟩,⟨.absent,rows⟩,⟨0,[⟨7,1,[]⟩]⟩,[nativeBody]⟩

private def argumentRow (n : Nat) : Argument Nat := .inr (.point (.var n))
private def argumentVal (l h : Nat) : Argument Nat := .inl (.interval (.ordinary (.var l)) (.ordinary (.var h)))
private def before : Endpoint Nat := .nominal 9 [argumentRow 1,argumentVal 2 3]
private def after : Endpoint Nat := .nominal 9 [argumentRow 11,argumentVal 12 13]
private def lowerOrigin : Origin := ⟨0,[71],before⟩
private def upperOrigin : Origin := ⟨10,[71],after⟩

private def captures (n : Nat) : Capture :=
  if n = 6 then ⟨7,8,9⟩ else ⟨4,5,6⟩

private def rowBoth : List (Atom Nat) :=
  [.rowLe (.var 1) (.var 7), .rowLe (.var 7) (.var 1),
   .rowLe (.var 11) (.var 9), .rowLe (.var 9) (.var 11)]

private def boundAtoms (l h : Nat) : List (Atom Nat) :=
  [.tyLe (.var l) (.var 4), .tyLe (.var 4) (.var l), .tyLe (.var h) (.var 6), .tyLe (.var 6) (.var h)]

private def plainAtoms (complete : Bool) : List (Atom Nat) :=
  rowBoth ++ boundAtoms 2 3 ++ (if complete then boundAtoms 12 13 else (boundAtoms 12 13).take 3)

private def authoredNativeState (complete : Bool) (table : CommonDeclaredNominalInspection.Registry) :
    Option GeneralDeclarativeI65.State := do
  let graph ← compile nativeAuthoredModes
  let book ← GeneralSourceMetadataBareBundle291.compile nativeSurface
  let env : Environment := ⟨3,1,1,nativeAuthoredModes,graph,book⟩
  pure ⟨⟨env,⟨⟨plainAtoms complete,[]⟩,[]⟩,[]⟩,table,[lowerOrigin,upperOrigin],[]⟩

private def correctTable : CommonDeclaredNominalInspection.Registry := List.replicate 9 [] ++ [layout]
private def crossedTable : CommonDeclaredNominalInspection.Registry := List.replicate 9 [] ++ [[valueInv,rowCov]]
private def correct : GeneralDeclarativeI65.State := (authoredNativeState true correctTable).get rfl
private def omitted : GeneralDeclarativeI65.State := (authoredNativeState false correctTable).get rfl
private def crossed : GeneralDeclarativeI65.State := (authoredNativeState true crossedTable).get rfl

private def profile (b : Binding) : Nat × Nat × Nat × Nat :=
  match b with
  | .row binder (.var a) (.var z) => (1,binder,a,z)
  | .value binder (.var a) (.var z) => (2,binder,a,z)
  | _ => (0,0,0,0)

theorem native_replay_preserves_both_complete_original_intervals_and_row_bounds499 :
    ((replayG06Deep499 correct captures 8 false sourcePattern before after).map
      (fun d => d.1.map profile)) = some [(1,6,1,11),(2,8,2,3),(2,8,12,13)] ∧
    checkG06Deep499 omitted captures 8 false sourcePattern before after = false ∧
    checkG06Deep499 crossed captures 8 false sourcePattern before after = false ∧
    checkG06Deep499 correct captures 1 false sourcePattern before after = false := by
  decide +kernel

private def effect : Common.Row := fun o => o = (56,[1,-2])
private def exampleModel : Model :=
  ⟨fun _ => (.base .int,effect),fun _ => none,
    fun n => if n = 0 then some before else if n = 10 then some after else none⟩

theorem native_replay_has_a_real_fitting_model499 : GeneralDeclarativeI65.Fits correct exampleModel := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro a h
    change a ∈ plainAtoms true at h
    simp only [plainAtoms,rowBoth,boundAtoms,ite_true,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact Common.rowLe_refl _ | exact subtype_refl _
  · intro a no
    change a ∈ [] at no
    cases no
  · intro a no
    change a ∈ [] at no
    cases no
  · intro a no
    change a ∈ [] at no
    cases no
  · intro a h
    change a ∈ [lowerOrigin, upperOrigin] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> rfl

theorem native_replay_same_model_has_original_ordered_row_and_value_bindings499 :
    ∃ d : Σ found, DeepRead correct captures false sourcePattern before after found,
      (replayG06Deep499 correct captures 8 false sourcePattern before after) = some d ∧
      d.1.map profile = [(1,6,1,11),(2,8,2,3),(2,8,12,13)] ∧
      ∀ b ∈ d.1, Binding.Denotes captures exampleModel b := by
  have ok := native_replay_preserves_both_complete_original_intervals_and_row_bounds499.1
  cases run : replayG06Deep499 correct captures 8 false sourcePattern before after with
  | none => simp [run] at ok
  | some d =>
    exact ⟨d,rfl,Option.some.inj (by simpa only [run,Option.map_some] using ok),
      fun b h => deep_binding_means_same_model d.2 exampleModel native_replay_has_a_real_fitting_model499 b h⟩

#print axioms g06_native_value_has_exact_four_ordinary_atoms499
#print axioms g06_native_row_has_exact_four_ordinary_atoms499
#print axioms checked_g06_native_deep_retains_exact_model_free_binding499
#print axioms exact_native_deep_read_has_sufficient_replay_fuel499
#print axioms native_deep_read_is_exactly_finite_g06_fuel499
#print axioms native_replay_preserves_both_complete_original_intervals_and_row_bounds499
#print axioms native_replay_has_a_real_fitting_model499
#print axioms native_replay_same_model_has_original_ordered_row_and_value_bindings499

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
