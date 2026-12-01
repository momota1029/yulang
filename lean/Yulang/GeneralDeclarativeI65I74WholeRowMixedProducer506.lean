import Yulang.GeneralDeclarativeI65I74OrdinaryRhsClaims506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (byMode)
open GeneralNominalCenteredHeadMatExpressions (translate)
open GeneralDeclarativeSubstitution320 (logical)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open G06Scope498

/-- The present producer's exact completeness fragment: the ordinary half
contains only fixed, indexed whole equations for the actual component. -/
def WholeRowOrdinaryFragment506 : List G06HeadWire499 → Prop
  | [] => True
  | .ordinary (.direct (.particular _))::ws => WholeRowOrdinaryFragment506 ws
  | .native _ _ _::ws => WholeRowOrdinaryFragment506 ws
  | _ => False

def collectOldOrdinaryClaims506 (s : GeneralDeclarativeI65.State) :
    List Capture → List Pattern → List G06HeadWire499 → Option (List OrdinaryKeyClaim506)
  | [],[],[] => some []
  | _::as,_::ps,.native _ _ _::ws => collectOldOrdinaryClaims506 s as ps ws
  | _::as,p::ps,.ordinary (.direct (.particular row))::ws => do
    let code ← translate (authoredRegistry s.current).constructors
      (interpretation s.current.environment.source.snapshot) p
    let stored ← s.current.ordinary.equations[row]?
    let rest ← collectOldOrdinaryClaims506 s as ps ws
    pure (orderedOrdinaryClaims506 .actual code stored.right ++ rest)
  | _,_,_ => none

/-- Exactly the observed old projections are reconstructed for every
successful original capture. Unsupported or malformed data is not accepted
without the original checker, even if the extraction produced some claims. -/
theorem original_accepted_whole_rows_reconstruct_every_ordinary_claim506
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture)
    (as : List Capture) (ps : List Pattern) (ws : List G06HeadWire499)
    (scope : WholeRowOrdinaryFragment506 ws)
    (yes : checkOrdinaryPartOfMixed506 s c as ps ws = true) :
    collectOldOrdinaryClaims506 s as ps ws = some
      ((ordinaryMixedLookups506 s as ps ws).map (fun q => (q,byMode (c q.1) q.2))) := by
  induction as generalizing ps ws with
  | nil => cases ps <;> cases ws <;> first | rfl | contradiction
  | cons a as ih =>
    cases ps with
    | nil => cases ws <;> contradiction
    | cons p ps =>
      cases ws with
      | nil => contradiction
      | cons w ws =>
        cases w with
        | native lower upper fuel => exact ih ps ws scope yes
        | ordinary w =>
          cases w with
          | endpoints l h => contradiction
          | direct w =>
            cases w with
            | structural sub => contradiction
            | particular row =>
              obtain ⟨front,rest⟩ := Bool.and_eq_true_iff.mp yes
              let cat := (authoredRegistry s.current).constructors
              let interp := interpretation s.current.environment.source.snapshot
              cases tr : translate cat interp p with
              | none =>
                have impossible : checkG06MixedHead499 s c a p (.ordinary (.direct (.particular row))) =
                    false := by simp [checkG06MixedHead499,checkG06OrdinaryHead499,show
                      translate (authoredRegistry s.current).constructors
                        (interpretation s.current.environment.source.snapshot) p = none from tr]
                exact Bool.noConfusion (front.symm.trans impossible)
              | some code =>
                have read :
                    checkG06ReadRow499 s.current.ordinary row a.center (logical c .actual code) = true := by
                  simp only [checkG06MixedHead499,checkG06OrdinaryHead499,show
                    translate (authoredRegistry s.current).constructors
                      (interpretation s.current.environment.source.snapshot) p = some code from tr,
                    Bool.and_eq_true_iff,checkG06Equation499] at front
                  exact front.2
                have eq := checked_g06_read_row_at_exact_index499.mp read
                have tail := ih ps ws scope rest
                have compile : translate (authoredRegistry s.current).constructors
                    (interpretation s.current.environment.source.snapshot) p = some code := tr
                simp [collectOldOrdinaryClaims506,ordinaryMixedLookups506,ordinaryHeadLookups506,
                  ordinaryCodeLookups506,equationLookups506,compile,eq,tail,Bind.bind,Option.bind,
                  List.map_append,exact_original_logical_rhs_supplies_its_full_ordered_claims506]

theorem authored_claim_collection_agrees_with_every_old_accepted_capture506
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture)
    (as : List Capture) (ps : List Pattern) (ws : List G06HeadWire499)
    (scope : WholeRowOrdinaryFragment506 ws)
    (yes : checkOrdinaryPartOfMixed506 s c as ps ws = true) :
    ∃ claims, collectOldOrdinaryClaims506 s as ps ws = some claims ∧
      CaptureAgree506 c (captureFromOrdinaryClaims506 claims) (ordinaryMixedLookups506 s as ps ws) := by
  let qs := ordinaryMixedLookups506 s as ps ws
  let claims : List OrdinaryKeyClaim506 := qs.map (fun q => (q,byMode (c q.1) q.2))
  refine ⟨claims,original_accepted_whole_rows_reconstruct_every_ordinary_claim506 s c as ps ws scope yes,?_⟩
  intro q present
  have seen : q ∈ claims.map Prod.fst :=
    List.mem_map.mpr ⟨(q,byMode (c q.1) q.2),List.mem_map.mpr ⟨q,present,rfl⟩,rfl⟩
  have consistent : ∀ t ∈ claims, t.2 = byMode (c t.1.1) t.1.2 := by
    intro t member
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp member
    rfl
  exact (a_consistent_claim_is_read_at_its_exact_projection506 claims c q seen consistent).symm

/-- No caller fallback. Reuse exactly the old fixed row keys as the ordinary
signature, and solve only remaining native end choices. -/
def readWholeRowMixedCapture506 (s : GeneralDeclarativeI65.State)
    (as : List Capture) (ps : List Pattern) (ws : List G06HeadWire499) :
    Option (VerifiedFixedMixedCapture505 s as ps ws) := do
  let claims ← collectOldOrdinaryClaims506 s as ps ws
  readExactFuelProjectedMixed506 s as ps ws (captureFromOrdinaryClaims506 claims)

theorem whole_row_mixed_search_is_unconditionally_sound_on_fixed_original_wires506
    (s : GeneralDeclarativeI65.State) (as : List Capture) (ps : List Pattern)
    (ws : List G06HeadWire499)
    (yes : (readWholeRowMixedCapture506 s as ps ws).isSome = true) :
    ∃ c, checkG06MixedHeadList499 s c as ps ws = true := by
  cases run : readWholeRowMixedCapture506 s as ps ws with
  | none => simp [run] at yes
  | some proof => exact ⟨proof.capture,proof.passed⟩

/-- Unconditional over captures on the stated wire-shape fragment, with the
original state, authored syntax, ordered wires and all supplied fuels fixed. -/
theorem whole_row_mixed_search_is_exact_without_a_supplied_ordinary_fallback506
    (s : GeneralDeclarativeI65.State) (as : List Capture) (ps : List Pattern)
    (ws : List G06HeadWire499) (scope : WholeRowOrdinaryFragment506 ws) :
    (readWholeRowMixedCapture506 s as ps ws).isSome = true ↔
      ∃ c, checkG06MixedHeadList499 s c as ps ws = true := by
  constructor
  · exact whole_row_mixed_search_is_unconditionally_sound_on_fixed_original_wires506 s as ps ws
  · rintro ⟨c,yes⟩
    have ordinary := (old_mixed_acceptance_splits_with_the_same_capture506 s c as ps ws yes).1
    obtain ⟨claims,picked,agreement⟩ :=
      authored_claim_collection_agrees_with_every_old_accepted_capture506 s c as ps ws scope ordinary
    have test := (exact_fuel_projected_mixed_selection_iff_original_compatible_capture506
      s as ps ws (captureFromOrdinaryClaims506 claims)).mpr ⟨c,yes,agreement⟩
    simpa [readWholeRowMixedCapture506,picked,Bind.bind,Option.bind] using test

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
