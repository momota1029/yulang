import Yulang.GeneralDeclarativeI65I74OrdinaryForcedKeys506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (byMode)
open GeneralNominalCenteredHeadMatExpressions (Expr translate)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open G06Scope498

def mixedOldOrdinaryCode506 (s : GeneralDeclarativeI65.State) (p : Pattern) : Option Expr :=
  translate (authoredRegistry s.current).constructors
    (interpretation s.current.environment.source.snapshot) p

/-- First component contains exactly the traversal of all literal equations;
second contains the full old frozen-binder test list in original order. -/
def mixedOrdinaryForcedShape506 (s : GeneralDeclarativeI65.State) :
    List Capture → List Pattern → List G06HeadWire499 → List G06CaptureLookup506 × List Nat
  | _::as,p::ps,.ordinary w::ws =>
    let later := mixedOrdinaryForcedShape506 s as ps ws
    match mixedOldOrdinaryCode506 s p with
    | none => later
    | some e => (ordinaryForcedKeysOnCode506 e w ++ later.1, frozenNamesOnCode506 e w ++ later.2)
  | _::as,_::ps,.native _ _ _::ws => mixedOrdinaryForcedShape506 s as ps ws
  | _,_,_ => ([],[])

def collectMixedForcedOrdinaryClaims506 (s : GeneralDeclarativeI65.State) :
    List Capture → List Pattern → List G06HeadWire499 → Option (List OrdinaryKeyClaim506)
  | [],[],[] => some []
  | _::as,_::ps,.native _ _ _::ws => collectMixedForcedOrdinaryClaims506 s as ps ws
  | _::as,p::ps,.ordinary w::ws => do
    let code ← mixedOldOrdinaryCode506 s p
    let claims ← recoverOrdinaryHeadClaimsOnCode506 s.current.ordinary code w
    let later ← collectMixedForcedOrdinaryClaims506 s as ps ws
    pure (claims++later)
  | _,_,_ => none

theorem mixed_ordinary_success_recovers_all_forced_keys_and_all_frozen_bounds506
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture)
    (as : List Capture) (ps : List Pattern) (ws : List G06HeadWire499)
    (yes : checkOrdinaryPartOfMixed506 s c as ps ws = true) :
    let data := mixedOrdinaryForcedShape506 s as ps ws
    collectMixedForcedOrdinaryClaims506 s as ps ws =
      some (data.1.map (fun q => (q,byMode (c q.1) q.2))) ∧
    ∀ n ∈ data.2, checkG06FrozenArgument499 s.current.ordinary (c n) = true ∧
      (n,.lower) ∈ data.1 ∧ (n,.upper) ∈ data.1 := by
  induction as generalizing ps ws with
  | nil =>
    cases ps <;> cases ws <;> try contradiction
    exact ⟨rfl,fun _ bad => by cases bad⟩
  | cons a as ih =>
    cases ps with
    | nil => cases ws <;> contradiction
    | cons p ps =>
      cases ws with
      | nil => contradiction
      | cons w ws =>
        cases w with
        | native l u f => exact ih ps ws yes
        | ordinary w =>
          obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp yes
          have later := ih ps ws tail
          cases translated : mixedOldOrdinaryCode506 s p with
          | none =>
            have k : translate (authoredRegistry s.current).constructors
                (interpretation s.current.environment.source.snapshot) p = none := translated
            simp [checkG06MixedHead499,checkG06OrdinaryHead499,k] at head
          | some e =>
            have go := accepted_ordinary_head_recovers_all_forced_keys_and_frozen_bounds506
              s.current.ordinary (authoredRegistry s.current).constructors
              (interpretation s.current.environment.source.snapshot) c a p w e translated head
            dsimp only
            simp only [mixedOrdinaryForcedShape506,translated]
            constructor
            · simp only [collectMixedForcedOrdinaryClaims506,translated,go.1,later.1,List.map_append,
                Bind.bind,Option.bind_some,Option.pure_def]
            · intro n seen
              rcases List.mem_append.mp seen with owns|remaining
              · have keys := every_frozen_name_has_forced_lower_and_upper_keys506 e w n owns
                exact ⟨go.2 n owns,List.mem_append_left _ keys.1,List.mem_append_left _ keys.2⟩
              · have other := later.2 n remaining
                exact ⟨other.1,List.mem_append_right _ other.2.1,List.mem_append_right _ other.2.2⟩

theorem original_mixed_ordinary_checks_follow_preserved_forced_keys_and_frozen_tests506
    (s : GeneralDeclarativeI65.State) (c d : Nat → Capture)
    (as : List Capture) (ps : List Pattern) (ws : List G06HeadWire499)
    (yes : checkOrdinaryPartOfMixed506 s c as ps ws = true)
    (same : CaptureAgree506 c d (mixedOrdinaryForcedShape506 s as ps ws).1)
    (frozen : ∀ n ∈ (mixedOrdinaryForcedShape506 s as ps ws).2,
      checkG06FrozenArgument499 s.current.ordinary (d n) = true) :
    checkOrdinaryPartOfMixed506 s d as ps ws = true := by
  induction as generalizing ps ws with
  | nil => cases ps <;> cases ws <;> exact yes
  | cons a as ih =>
    cases ps with
    | nil => cases ws <;> contradiction
    | cons p ps =>
      cases ws with
      | nil => contradiction
      | cons w ws =>
        cases w with
        | native l u f => exact ih ps ws yes same frozen
        | ordinary w =>
          obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp yes
          cases translated : mixedOldOrdinaryCode506 s p with
          | none =>
            have k : translate (authoredRegistry s.current).constructors
                (interpretation s.current.environment.source.snapshot) p = none := translated
            simp [checkG06MixedHead499,checkG06OrdinaryHead499,k] at head
          | some e =>
            simp only [mixedOrdinaryForcedShape506,translated] at same frozen
            have split := capture_agree_parts506 same
            have headNew := ordinary_head_acceptance_is_preserved_by_forced_keys_and_frozen_checks506
              s.current.ordinary (authoredRegistry s.current).constructors
              (interpretation s.current.environment.source.snapshot) c d a p w e translated head
              split.1 (fun n nmem => frozen n (List.mem_append_left _ nmem))
            have tailNew := ih ps ws tail split.2 (fun n nmem => frozen n (List.mem_append_right _ nmem))
            exact Bool.and_eq_true_iff.mpr ⟨headNew,tailNew⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
