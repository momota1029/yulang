import Yulang.GeneralDeclarativeI65I74I112OldBoundaryControl571

set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

/-! Independent scope control for the original I-112 positive, not a
language-level rejection and not a proof of the fixed repair proposition. -/
namespace Yulang.GeneralDeclarativeI65.I72.I112Repair571.NamedMixedBoundary
open GeneralDeclarativeI65
open Yulang.G21OriginalKind535 (intArgument)
open Yulang.G21OriginalKind535.Actual
open Yulang.G21OriginalKind535.Fixture (layout row val valueInv)
open Yulang.I107FixedGoals550.MixedOriginal (authoredRowState intChildren)

private theorem original_mixed_translation_is_outside_the_ordinary_lane :
    Yulang.GeneralNominalCenteredHeadMatExpressions.translate (Yulang.GeneralDeclarativeWitnessDeclaredState357.authoredRegistry authoredRowState.current).constructors
      (Yulang.GeneralSourceMetadataRows291.interpretation authoredRowState.current.environment.source.snapshot)
      (.app 9 intChildren) = none := by rfl

private theorem no_deep_scalar_at_ordinary_points (capture : Nat → Yulang.GeneralDeclarativeWhere319.Capture)
    (context : Bool) (found : List Binding)
    (h : DeepRead authoredRowState capture context (.app 20 []) (.ordinary (.base .int))
      (.ordinary (.base .int)) found) : False := by
  cases h

theorem actual_declared_deep_reader_does_not_have_the_rigid_ordinary_leaf
    (capture : Nat → Yulang.GeneralDeclarativeWhere319.Capture) (found : List Binding)
    (h : DeepRead authoredRowState capture false (.app 9 intChildren) left right found) : False := by
  cases h with
  | nominal use named mode slots =>
    have row : authoredRowState.modes[9]? = some layout := rfl
    have e := Option.some.inj (mode.symm.trans row)
    subst e
    change DeepArguments authoredRowState capture false layout intChildren
      [Yulang.G21OriginalKind535.Fixture.row 5,Yulang.G21OriginalKind535.Fixture.val 11,Yulang.G21OriginalKind535.Fixture.row 12,intArgument]
      [Yulang.G21OriginalKind535.Fixture.row 7,Yulang.G21OriginalKind535.Fixture.val 14,Yulang.G21OriginalKind535.Fixture.row 15,intArgument] found at slots
    cases slots with
    | cons _ slots =>
      cases slots with
      | cons _ slots =>
        cases slots with
        | cons _ slots =>
          cases slots with
          | cons last _ =>
            cases last with
            | invariantValue first _ => exact no_deep_scalar_at_ordinary_points _ _ _ first

private theorem exact_fixture_origin_route {r : Origin} {i : Nat}
    (h : OriginRoute authoredRowState r i) : r.slot = i := by
  cases h with
  | direct => rfl
  | authored actual => cases actual

private theorem exact_lower_of_window {p} (w : ModeWindow authoredRowState ⟨1,3,2⟩ p) :
    w.lower.endpoint = left := by
  have r : w.lower = lo ∨ w.lower = hi := by
    exact List.mem_cons.mp w.lowerAuthored |>.imp_right List.mem_singleton.mp
  rcases r with present|impossible
  · rw [present]; rfl
  · have stamp := exact_fixture_origin_route w.lo
    rw [impossible] at stamp
    change 2 = 1 at stamp
    cases stamp

private theorem exact_upper_of_window {p} (w : ModeWindow authoredRowState ⟨1,3,2⟩ p) :
    w.upper.endpoint = right := by
  have r : w.upper = lo ∨ w.upper = hi := by
    exact List.mem_cons.mp w.upperAuthored |>.imp_right List.mem_singleton.mp
  rcases r with impossible|present
  · have stamp := exact_fixture_origin_route w.hi
    rw [impossible] at stamp
    change 1 = 2 at stamp
    cases stamp
  · rw [present]; rfl

theorem no_existing_named_deep_head_at_the_mixed_rigid_fixture
    (capture : Nat → Yulang.GeneralDeclarativeWhere319.Capture) :
    ¬ DeepHead authoredRowState capture ⟨1,3,2⟩ (.app 9 intChildren) := by
  intro h
  cases h with
  | ordinary source =>
    obtain ⟨_,expr,translated,_⟩ := source
    rw [original_mixed_translation_is_outside_the_ordinary_lane] at translated
    cases translated
  | declared w read =>
    rw [exact_lower_of_window w,exact_upper_of_window w] at read
    exact actual_declared_deep_reader_does_not_have_the_rigid_ordinary_leaf capture _ read

theorem no_existing_named_source_head_at_the_mixed_rigid_fixture :
    ¬ Nonempty (SourceHead authoredRowState q original) := by
  rintro ⟨h⟩
  cases h with
  | ordered capture pairs =>
    change Yulang.CommonRoleOutermostResolver.All₂ (DeepHead authoredRowState capture)
      [⟨1,3,2⟩] [.app 9 intChildren] at pairs
    cases pairs with
    | cons hd _ => exact no_existing_named_deep_head_at_the_mixed_rigid_fixture capture hd
  | joined joined =>
    have seen := joined.head
    change [.app 9 intChildren] = [joined.written] at seen
    have writtenEq := (List.cons.inj seen).1
    have impossible := joined.normalized
    rw [← writtenEq] at impossible
    cases impossible

open Yulang.I107FixedGoals550 (OldOriginalSelected)
open Checker408 (Result)

theorem there_is_no_old_named_election_on_this_original_mixed_candidate
    (atlas : B6OccurrenceAtlas401 authoredRowState) (rules : SourcePrimitives) (report : Result) :
    ¬ OldOriginalSelected rules ⟨⟨authoredRowState,atlas⟩,q⟩ report 0 := by
  rintro ⟨d,e,seen,authored,_,_⟩
  have exactSeat : d = original := (Option.some.inj (show some original = some d from seen)).symm
  have source := e.head
  rw [authored,exactSeat] at source
  exact no_existing_named_source_head_at_the_mixed_rigid_fixture ⟨source⟩

end Yulang.GeneralDeclarativeI65.I72.I112Repair571.NamedMixedBoundary
