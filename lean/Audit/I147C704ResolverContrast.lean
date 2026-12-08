import Yulang.I147ThunkNonEnumerationC704
import Yulang.I147FrozenBoundaryRegressionsC704

/-! This audit is a separate consumer of the fixed entry, not a producer input.
Keep the source tree fixed and independently mutate the resolved table.
Then keep the table fixed and mutate the actual lexical send argument. -/
namespace Yulang.I147.C704.ResolverAudit
open Yulang.I143.C688.SymbolicCenter (Ref)
open Yulang.I143.C689
open Yulang.I144.C690.Fragment (Program test)
open Yulang.I144.C690.EntryPoint (original)
open Yulang.I146.C701.Send (Sites)
open Yulang.I146.C702.Records.UseModel (Tree)
open Yulang.I146.C702.Records.Policy.Trees (ast)
open Yulang.I146.C703
open FamilyBoundary (Mode)
open Fixed

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

def t : Tree := .pair (.pair (.call .unit) .value) (.call .bool)
def targetRef : Ref 2 := ⟨230,0⟩
def decoyRef : Ref 2 := ⟨231,1⟩
def coherent : List (Ref 2) := [targetRef,decoyRef,targetRef]
def goodSites : Sites coherent := ⟨2,0,targetRef,rfl,rfl⟩
def aligned : SymbolicEntry.Input 2 := (Mode.record 991).input t goodSites
def equalCentreWrongDeclaration : SymbolicEntry.Input 2 :=
  {aligned with table := [targetRef,decoyRef,⟨232,0⟩]}
def inconsistentUnusedEntry : SymbolicEntry.Input 2 :=
  {aligned with table := coherent ++ [⟨230,1⟩]}
def wrongLexicalArgument : SymbolicEntry.Input 2 :=
  {aligned with ast := .lam (.letE Capture.idAst
    (.letE (Capture.Lambda (Mode.fields (table := coherent) 991))
      (.pair (ast t) (.app goodSites.input.ast (.var 1)))))}

theorem different_resolver_positions_same_identity_returns :
    let p := Program.family (s := 1) aligned
    FPrime p ∧ ∃ a, run p = .returned [a] := by
  exact ⟨rfl,_,rfl⟩

theorem equal_centre_with_different_declaration_is_not_alignment :
    let p := Program.family (s := 1) equalCentreWrongDeclaration
    test p = true ∧ Source.familyScope equalCentreWrongDeclaration = false ∧
      ¬ FPrime p ∧ run p = .deferred (original p) := by
  refine ⟨rfl,rfl,?_,rfl⟩
  intro h; cases h

theorem local_readback_success_does_not_override_global_resolver_incoherence :
    let p := Program.family (s := 1) inconsistentUnusedEntry
    Source.familyScope inconsistentUnusedEntry = true ∧ (checkedChoice p).isSome = true ∧
      ¬ FPrime p ∧ run p = .deferred (original p) := by
  let p := Program.family (s := 1) inconsistentUnusedEntry
  refine ⟨rfl,Fixed.every_selected_source_gets_an_actual_checked_scheme p rfl,?_,rfl⟩
  intro h; cases h

theorem changing_the_actual_binder_to_the_saved_function_defers :
    let p := Program.family (s := 1) wrongLexicalArgument
    test p = true ∧ Source.familyScope wrongLexicalArgument = false ∧
      ¬ FPrime p ∧ run p = .deferred (original p) := by
  refine ⟨rfl,rfl,?_,rfl⟩
  intro h; cases h

#print axioms different_resolver_positions_same_identity_returns
#print axioms equal_centre_with_different_declaration_is_not_alignment
#print axioms local_readback_success_does_not_override_global_resolver_incoherence
#print axioms changing_the_actual_binder_to_the_saved_function_defers
end Yulang.I147.C704.ResolverAudit
