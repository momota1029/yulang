import Yulang.GeneralDeclarativeI65I74OriginalStructuralCatalogueExact506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeWhere319 (Capture)
open GeneralNominalMaterialization (Mode)
open GeneralDeclarationPatterns (Pattern)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open G06Scope498

def completeEquationAlternatives506 (s : GeneralDeclarativeHead320.State)
    (physical : Nat) (code : Expr) : List G06EquationWire499 :=
  (wholePhysicalRowsFor506 s physical).map .particular ++
    (originalStructuralWireCatalogue506 s physical code).map .structural

theorem equation_alternatives_cover_every_old_checked_equation506
    (s : GeneralDeclarativeHead320.State) (c : Nat → Capture) (m : Mode)
    (name : Nat) (code : Expr) (w : G06EquationWire499)
    (yes : checkG06Equation499 s c m name code w = true) :
    ∃ replacement ∈ completeEquationAlternatives506 s name code,
      checkG06Equation499 s c m name code replacement = true := by
  cases w with
  | particular row =>
    have stored := checked_g06_read_row_at_exact_index499.mp yes
    have range := (List.getElem?_eq_some_iff.mp stored).1
    have h : row ∈ wholePhysicalRowsFor506 s name :=
      List.mem_filter.mpr ⟨List.mem_range.mpr range,by simp [stored]⟩
    exact ⟨.particular row,List.mem_append_left _ (List.mem_map.mpr ⟨row,h,rfl⟩),yes⟩
  | structural w =>
    obtain ⟨v,h,check⟩ := original_structural_wire_catalogue_covers_each_accepted_read506
      s c m name code w yes
    exact ⟨.structural v,List.mem_append_right _ (List.mem_map.mpr ⟨v,h,rfl⟩),check⟩

/-- All choices for the ordinary original direct or endpoints receipt,
including endpoint pairs mixing indexed whole rows and structural paths. -/
def originalOrdinaryCenterChoices506 (s : GeneralDeclarativeHead320.State)
    (a : Capture) (code : Expr) : List G06CenterWire499 :=
  (completeEquationAlternatives506 s a.center code).map .direct ++
    (completeEquationAlternatives506 s a.lower code).flatMap fun l =>
      (completeEquationAlternatives506 s a.upper code).map (.endpoints l)

def originalMixedHeadAlternatives506 (s : GeneralDeclarativeI65.State) (a : Capture)
    (p : Pattern) : List G06HeadWire499 :=
  ((mixedOldOrdinaryCode506 s p).toList.flatMap fun code =>
    (originalOrdinaryCenterChoices506 s.current.ordinary a code).map .ordinary) ++
    wholeNativeAlternatives506 s a p

/-- Every old accepted head wire has some enumerated alternative accepted
by the same capture. This theorem imposes no whole/structural restriction. -/
theorem original_mixed_alternatives_cover_every_successful_old_head_wire506
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture) (a : Capture)
    (p : Pattern) (w : G06HeadWire499)
    (yes : checkG06MixedHead499 s c a p w = true) :
    ∃ replacement ∈ originalMixedHeadAlternatives506 s a p,
      checkG06MixedHead499 s c a p replacement = true := by
  cases w with
  | native l h f =>
    obtain ⟨new,listed,good⟩ := generated_whole_native_alternatives_cover_every_old_scoped_positive506
      s c a p (.native l h f) trivial yes
    exact ⟨new,List.mem_append_right _ listed,good⟩
  | ordinary w =>
    let cat := (GeneralDeclarativeWitnessDeclaredState357.authoredRegistry s.current).constructors
    let interp := GeneralSourceMetadataRows291.interpretation s.current.environment.source.snapshot
    cases got : mixedOldOrdinaryCode506 s p with
    | none =>
      have cannot : GeneralNominalCenteredHeadMatExpressions.translate cat interp p = none := got
      change checkG06OrdinaryHead499 s.current.ordinary cat interp c a p w = true at yes
      simp [checkG06OrdinaryHead499,cannot] at yes
    | some code =>
      have tr : GeneralNominalCenteredHeadMatExpressions.translate cat interp p = some code := got
      have put (v : G06CenterWire499) (listed : v ∈ originalOrdinaryCenterChoices506 s.current.ordinary a code) :
          G06HeadWire499.ordinary v ∈ originalMixedHeadAlternatives506 s a p := by
        apply List.mem_append_left
        apply List.mem_flatMap.mpr
        exact ⟨code,by simp [got],List.mem_map.mpr ⟨v,listed,rfl⟩⟩
      change checkG06OrdinaryHead499 s.current.ordinary cat interp c a p w = true at yes
      cases w with
      | direct head =>
        simp only [checkG06OrdinaryHead499,tr,Bool.and_eq_true_iff] at yes
        obtain ⟨v,listed,check⟩ := equation_alternatives_cover_every_old_checked_equation506
          s.current.ordinary c .actual a.center code head yes.2
        refine ⟨.ordinary (.direct v),put _ (List.mem_append_left _
          (List.mem_map.mpr ⟨v,listed,rfl⟩)),?_⟩
        change checkG06OrdinaryHead499 s.current.ordinary cat interp c a p (.direct v) = true
        simp [checkG06OrdinaryHead499,tr,yes.1,check]
      | endpoints low high =>
        simp only [checkG06OrdinaryHead499,tr,Bool.and_eq_true_iff] at yes
        obtain ⟨v,vl,okL⟩ := equation_alternatives_cover_every_old_checked_equation506
          s.current.ordinary c .lower a.lower code low yes.2.2.1
        obtain ⟨u,ul,okH⟩ := equation_alternatives_cover_every_old_checked_equation506
          s.current.ordinary c .upper a.upper code high yes.2.2.2
        refine ⟨.ordinary (.endpoints v u),put _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨v,vl,List.mem_map.mpr ⟨u,ul,rfl⟩⟩)),?_⟩
        change checkG06OrdinaryHead499 s.current.ordinary cat interp c a p (.endpoints v u) = true
        simp [checkG06OrdinaryHead499,tr,yes.1,yes.2.1,okL,okH]

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
