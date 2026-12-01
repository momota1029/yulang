import Yulang.GeneralDeclarativeI65I74G21OwnedAlternativeReceipt537

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeLowerKnown321 (Alias)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeI65 (State)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)
open GeneralDeclarativeI65.I72.ObservationSyntax471 (isDefinedAt)
open GeneralDeclarativeI65.I72.ObservationRawAlias471
  (ClassWire connectedKeys checkWholeClass checked_class_is_exact_for_every_name)
open GeneralDeclarativeWitnessLiteral349 (eqExpr eq_expr)
open Yulang.QuotientObservation471 (Wire ReturnsUpToEquality)

def coverAlignedDefinitionRows537 (raw : Raw537) (name : Nat) (cls : ClassWire)
    (table : GraphTable537 n) (key : Nat) (edges : List (Kind × Fin n))
    (expected : Expr) (proofs : List (AlternativeWire537 n)) : Bool :=
  checkWholeClass raw name cls &&
  (List.range raw.equations.length).all fun ordinal =>
    match raw.equations[ordinal]? with
    | none => false
    | some row =>
      if (decide (row.left ∈ connectedKeys cls) && isDefinedAt row.left row) then
        eqExpr row.right expected || proofs.any (fun w =>
          decide (w.rawOrdinal = ordinal) && checkOwnedAlternative537 raw name cls table key edges w)
      else true

theorem aligned_coverage_accounts_for_every_actual_raw_ordinal537
    {raw name cls} {table : GraphTable537 n} {key edges expected proofs}
    (ok : coverAlignedDefinitionRows537 raw name cls table key edges expected proofs = true) :
    ∀ ordinal row, raw.equations[ordinal]? = some row → Alias raw name row.left →
      isDefinedAt row.left row = true →
      row.right = expected ∨
        ∃ wire ∈ proofs, wire.rawOrdinal = ordinal ∧
          ∃ body, row.right = .nominal key body ∧ OrderedFiniteAlignment537 table edges body wire.childTargets := by
  intro ordinal row address linked defined
  unfold coverAlignedDefinitionRows537 at ok
  obtain ⟨classCheck,all⟩ := Bool.and_eq_true_iff.mp ok
  have inside := List.mem_range.mpr ((List.getElem?_eq_some_iff.mp address).1)
  have proof := List.all_eq_true.mp all ordinal inside
  have neighbor := (checked_class_is_exact_for_every_name classCheck _).mpr linked
  rw [address] at proof
  simp only [decide_eq_true neighbor,defined,Bool.and_true,ite_true] at proof
  rcases Bool.or_eq_true_iff.mp proof with same|covered
  · exact .inl ((eq_expr ..).mp same)
  · obtain ⟨wire,found,pair⟩ := List.any_eq_true.mp covered
    obtain ⟨number,check⟩ := Bool.and_eq_true_iff.mp pair
    have physical := of_decide_eq_true number
    obtain ⟨actual,body,lookup,_,_,shapeForm,edges⟩ :=
      original_alternative_receipt_uses_the_same_owner_and_every_real_operand537 check
    rw [physical] at lookup
    have same : actual = row := Option.some.inj (lookup.symm.trans address)
    exact .inr ⟨wire,found,physical,body,by rw [←same]; exact shapeForm,edges⟩

def checkAlignedParent537 (s : State) (pos : Positions p) (table : GraphTable537 n)
    (cell : Fin n) (claim : NativeNodeWire537 p n) (alternatives : List (AlternativeWire537 n)) : Bool :=
  match claim, (table cell).label with
  | .parent site _, .nominal key edges =>
    match readOriginalKindInput s site.request site.authored, readNativeSiteWire537 s pos site with
    | some source,some actual =>
      coverAlignedDefinitionRows537 s.current.ordinary source.input.lower (pos.classes.get site.root)
        table key edges (.nominal actual.frontier.key actual.frontier.actual) alternatives
    | _,_ => false
  | .leaf ..,.ground _ => true
  | _,_ => false

def checkSourceTableWithAlt537 (s : State) (pos : Positions p) (tab : GraphTable537 n)
    (w : Fin n → NativeNodeWire537 p n) (alternatives : Fin n → List (AlternativeWire537 n)) : Bool :=
  checkedNativeSourceTable537 s pos tab w &&
  (List.finRange n).all (fun i => checkAlignedParent537 s pos tab i (w i) (alternatives i))

def replaySourceTableWithAlt537 (s : State) (pos : Positions p) (tab : GraphTable537 n)
    (w : Fin n → NativeNodeWire537 p n) (alt : Fin n → List (AlternativeWire537 n))
    (i : Fin n) {k : Nat} (claim : Wire n k) : Option Bool :=
  if checkSourceTableWithAlt537 s pos tab w alt then replayNativeTable537 s pos tab w i claim
  else none

theorem completed_alternative_table_replays_the_same_independently_checked_quotient537
    {s : State} {pos : Positions p} {tab : GraphTable537 n}
    {w : Fin n → NativeNodeWire537 p n} {alt}
    (covered : checkSourceTableWithAlt537 s pos tab w alt = true) (i : Fin n) :
    ((∃ (k : Nat) (c : Wire n k), replaySourceTableWithAlt537 s pos tab w alt i c = some true) ↔
      ReturnsUpToEquality tab.graph i) ∧
    ((∃ (k : Nat) (c : Wire n k), replaySourceTableWithAlt537 s pos tab w alt i c = some false) ↔
      ¬ ReturnsUpToEquality tab.graph i) := by
  have source := (Bool.and_eq_true_iff.mp covered).1
  have r := exact_original_table_with_fixed_root_replays_its_scoped_quotient_return537
    (native_table_checker_is_sound_and_complete_for_the_scoped_original_graph537.mp source) i
  simpa [replaySourceTableWithAlt537,covered] using r

end Yulang.G21OriginalKind535
