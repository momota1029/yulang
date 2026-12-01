import Yulang.GeneralDeclarativeI65I74G21OriginalFiniteTypedTable537

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeLowerKnown321 (Alias)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeI65 (State)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open GeneralDeclarativeI65.I72.ObservationRawAlias471
  (ClassWire connectedKeys checkWholeClass checked_class_is_exact_for_every_name)
open GeneralDeclarativeI65.I72.ObservationAliasHead472 (allDefinitions)
open GeneralDeclarativeI65.I72.ObservationSyntax471 (isDefinedAt)
open GeneralDeclarativeWitnessLiteral349 (eqExpr eq_expr)
open Yulang.QuotientObservation471 (Wire)

abbrev Raw537 := GeneralDeclarativeHead320.State

def checkAllOriginalDefinitions537 (raw : Raw537) (name : Nat) (where_ : ClassWire)
    (expected : Expr) : Bool :=
  checkWholeClass raw name where_ &&
    (allDefinitions raw where_).all (fun row => eqExpr row.right expected)

theorem raw_alternative_check_iff_every_existing_defined_alias_row_matches537
    {raw name where_ expected} :
    checkAllOriginalDefinitions537 raw name where_ expected = true ↔
      checkWholeClass raw name where_ = true ∧
      ∀ row ∈ raw.equations, Alias raw name row.left → isDefinedAt row.left row = true →
        row.right = expected := by
  constructor
  · intro ok
    obtain ⟨g,sub⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨g,?_⟩
    intro row h related definition
    have linked := (checked_class_is_exact_for_every_name g _).mpr related
    have inside : row ∈ allDefinitions raw where_ :=
      List.mem_filter.mpr ⟨h,Bool.and_eq_true_iff.mpr ⟨decide_eq_true linked,definition⟩⟩
    exact (eq_expr ..).mp (List.all_eq_true.mp sub _ inside)
  · rintro ⟨ok,others⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨ok,List.all_eq_true.mpr ?_⟩
    intro row member
    obtain ⟨h,c⟩ := List.mem_filter.mp member
    obtain ⟨has,defined⟩ := Bool.and_eq_true_iff.mp c
    exact (eq_expr ..).mpr
      (others _ h ((checked_class_is_exact_for_every_name ok _).mp (of_decide_eq_true has)) defined)

/-- A deliberately strict coverage cut: different physical definitions
must eventually obtain their own checked equality alignment. Mere
satisfaction in an old model is not that alignment. -/
def replayAllOriginalParentRows537 (s : State) (pos : Positions p) (u : NativeSiteWire537 p) : Bool :=
  match readOriginalKindInput s u.request u.authored, readNativeSiteWire537 s pos u with
  | some original,some seen =>
      checkAllOriginalDefinitions537 s.current.ordinary original.input.lower
        (pos.classes.get u.root) (.nominal seen.frontier.key seen.frontier.actual)
  | _,_ => false

def ExactAllOriginalParentRows537 (s : State) (pos : Positions p) (u : NativeSiteWire537 p) : Prop :=
  ∃ (a : OriginalKindInput s u.request u.authored) (f : FullNativeObservation537),
    readOriginalKindInput s u.request u.authored = some a ∧ ExactNativeSiteWire537 s pos u f ∧
    checkWholeClass s.current.ordinary a.input.lower (pos.classes.get u.root) = true ∧
    ∀ row ∈ s.current.ordinary.equations, Alias s.current.ordinary a.input.lower row.left →
      isDefinedAt row.left row = true → row.right = .nominal f.frontier.key f.frontier.actual

theorem replay_of_all_original_parent_rows_is_exact_for_this_literal_subcase537
    {s : State} {pos : Positions p} {u : NativeSiteWire537 p} :
    replayAllOriginalParentRows537 s pos u = true ↔ ExactAllOriginalParentRows537 s pos u := by
  constructor
  · intro yes
    unfold replayAllOriginalParentRows537 at yes
    split at yes
    · rename_i a f original observed
      obtain ⟨classCheck,every⟩ := raw_alternative_check_iff_every_existing_defined_alias_row_matches537.mp yes
      exact ⟨a,f,original,full_native_observation_is_exact_without_dropping_any_original_slot537.mp observed,
        classCheck,every⟩
    · cases yes
  · rintro ⟨a,f,atInput,active,classCheck,every⟩
    have z : readNativeSiteWire537 s pos u = some f :=
      full_native_observation_is_exact_without_dropping_any_original_slot537.mpr active
    have r := raw_alternative_check_iff_every_existing_defined_alias_row_matches537.mpr ⟨classCheck,every⟩
    simp [replayAllOriginalParentRows537,atInput,z,r]

def checkParentDefinitionCoverage537 (s : State) (pos : Positions p)
    (w : Fin n → NativeNodeWire537 p n) : Bool :=
  (List.finRange n).all fun i =>
    match w i with
    | .parent u _ => replayAllOriginalParentRows537 s pos u
    | .leaf .. => true

theorem parent_definition_coverage_is_exact_on_every_parent_ticket537
    {s : State} {pos : Positions p} {w : Fin n → NativeNodeWire537 p n} :
    checkParentDefinitionCoverage537 s pos w = true ↔
      ∀ i u es, w i = .parent u es → ExactAllOriginalParentRows537 s pos u := by
  constructor
  · intro h i u es atWire
    have check := List.all_eq_true.mp h i (by simp)
    change (match w i with
      | .parent u _ => replayAllOriginalParentRows537 s pos u
      | .leaf .. => true) = true at check
    rw [atWire] at check
    exact replay_of_all_original_parent_rows_is_exact_for_this_literal_subcase537.mp check
  · intro every
    unfold checkParentDefinitionCoverage537
    apply List.all_eq_true.mpr
    intro i _
    split
    · rename_i u es atWire
      exact replay_of_all_original_parent_rows_is_exact_for_this_literal_subcase537.mpr (every i u es atWire)
    · rfl

def replayWithLiteralAlternativeCoverage537 (s : State) (pos : Positions p)
    (table : GraphTable537 n) (w : Fin n → NativeNodeWire537 p n)
    (i : Fin n) {k : Nat} (claim : Wire n k) : Option Bool :=
  if checkParentDefinitionCoverage537 s pos w then
    replayNativeTable537 s pos table w i claim
  else none

end Yulang.G21OriginalKind535
