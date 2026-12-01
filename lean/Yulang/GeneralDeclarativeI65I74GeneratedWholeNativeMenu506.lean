import Yulang.GeneralDeclarativeI65I74FixedMixedMenu506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Origin)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Pattern normalize)
open G06Scope498

def WholeOrNativeWire506 : G06HeadWire499 → Prop
  | .ordinary (.direct (.particular _)) => True
  | .ordinary (.endpoints (.particular _) (.particular _)) => True
  | .native _ _ _ => True
  | _ => False

def wholePhysicalRowsFor506 (s : GeneralDeclarativeHead320.State) (name : Nat) : List Nat :=
  (List.range s.equations.length).filter fun row =>
    (s.equations[row]?.map fun eq => decide (eq.left=name)).getD false

private theorem whole_row_is_listed_if_the_actual_equation_check_succeeds506
    {s : GeneralDeclarativeHead320.State} {row name : Nat} {rhs : GeneralNominalCenteredHeadMatExpressions.Expr}
    (ok : checkG06ReadRow499 s row name rhs = true) :
    row ∈ wholePhysicalRowsFor506 s name := by
  have eq := checked_g06_read_row_at_exact_index499.mp ok
  exact List.mem_filter.mpr
    ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp eq).1,by simp [eq]⟩

def directWholeAlternatives506 (s : GeneralDeclarativeI65.State) (a : Capture) : List G06HeadWire499 :=
  (wholePhysicalRowsFor506 s.current.ordinary a.center).map
    (fun row => .ordinary (.direct (.particular row)))

def endpointWholeAlternatives506 (s : GeneralDeclarativeI65.State) (a : Capture) : List G06HeadWire499 :=
  (wholePhysicalRowsFor506 s.current.ordinary a.lower).flatMap fun l =>
    (wholePhysicalRowsFor506 s.current.ordinary a.upper).map fun h =>
      .ordinary (.endpoints (.particular l) (.particular h))

def declaredNativeAlternatives506 (s : GeneralDeclarativeI65.State) (a : Capture)
    (p : Pattern) : List G06HeadWire499 :=
  let indices := List.range s.origins.length
  indices.flatMap fun l => indices.filterMap fun h =>
    if (nativeFixedTaskAtIndices505 s a p l h).isSome
    then some (.native l h (2*nativePatternMass504 (normalize p)+2)) else none

def wholeNativeAlternatives506 (s : GeneralDeclarativeI65.State) (a : Capture)
    (p : Pattern) : List G06HeadWire499 :=
  directWholeAlternatives506 s a ++ endpointWholeAlternatives506 s a ++ declaredNativeAlternatives506 s a p

theorem every_generated_alternative_is_whole_ordinary_or_native506
    (s : GeneralDeclarativeI65.State) (a : Capture) (p : Pattern)
    (w : G06HeadWire499) (seen : w ∈ wholeNativeAlternatives506 s a p) :
    WholeOrNativeWire506 w := by
  simp only [wholeNativeAlternatives506,List.mem_append] at seen
  rcases seen with (direct|ends)|native
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp direct
    trivial
  · obtain ⟨_,_,more⟩ := List.mem_flatMap.mp ends
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp more
    trivial
  · obtain ⟨l,_,more⟩ := List.mem_flatMap.mp native
    obtain ⟨h,_,present⟩ := List.mem_filterMap.mp more
    split at present
    · have eq := Option.some.inj present
      subst w
      trivial
    · contradiction

private theorem actual_origin_pair_has_two_in_range_indices506
    {s : GeneralDeclarativeI65.State} {a : Capture} {p : Pattern} {l h : Nat} {lo hi : Origin}
    (seen : readG06NativeSourcePair499 s a p l h = some (lo,hi)) :
    l < s.origins.length ∧ h < s.origins.length := by
  unfold readG06NativeSourcePair499 at seen
  change (s.origins[l]?.bind fun first => s.origins[h]?.bind fun last =>
    if checkG06NativeEndpoints499 a s p first last then some (first,last) else none) = some (lo,hi) at seen
  obtain ⟨_,atL,tail⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨_,atR,_⟩ := Option.bind_eq_some_iff.mp tail
  exact ⟨(List.getElem?_eq_some_iff.mp atL).1,(List.getElem?_eq_some_iff.mp atR).1⟩

/-- Every accepted old whole/native alternative has a generated counterpart
with the same old capture. Whole rows remain at the same indices; only native
discovery supplies a fresh proven sufficient replay budget. -/
theorem generated_whole_native_alternatives_cover_every_old_scoped_positive506
    (s : GeneralDeclarativeI65.State) (c : Nat → Capture) (a : Capture)
    (p : Pattern) (w : G06HeadWire499)
    (scope : WholeOrNativeWire506 w) (yes : checkG06MixedHead499 s c a p w = true) :
    ∃ w' ∈ wholeNativeAlternatives506 s a p, checkG06MixedHead499 s c a p w' = true := by
  cases w with
  | ordinary w =>
    cases compiled : mixedOldOrdinaryCode506 s p with
    | none =>
      have h : GeneralNominalCenteredHeadMatExpressions.translate
          (GeneralDeclarativeWitnessDeclaredState357.authoredRegistry s.current).constructors
          (GeneralSourceMetadataRows291.interpretation s.current.environment.source.snapshot) p = none := compiled
      simp [checkG06MixedHead499,checkG06OrdinaryHead499,h] at yes
    | some e =>
      have h : GeneralNominalCenteredHeadMatExpressions.translate
          (GeneralDeclarativeWitnessDeclaredState357.authoredRegistry s.current).constructors
          (GeneralSourceMetadataRows291.interpretation s.current.environment.source.snapshot) p = some e := compiled
      cases w with
      | direct eq =>
        cases eq with
        | structural x => contradiction
        | particular row =>
          refine ⟨.ordinary (.direct (.particular row)),List.mem_append_left _
            (List.mem_append_left _ (List.mem_map.mpr ⟨row,?_,rfl⟩)),yes⟩
          simp only [checkG06MixedHead499,checkG06OrdinaryHead499,h,Bool.and_eq_true_iff,checkG06Equation499] at yes
          exact whole_row_is_listed_if_the_actual_equation_check_succeeds506 yes.2
      | endpoints l r =>
        cases l <;> cases r <;> try contradiction
        rename_i low high
        refine ⟨.ordinary (.endpoints (.particular low) (.particular high)),List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨low,?_,List.mem_map.mpr ⟨high,?_,rfl⟩⟩)),yes⟩
        all_goals
          simp only [checkG06MixedHead499,checkG06OrdinaryHead499,h,Bool.and_eq_true_iff,checkG06Equation499] at yes
        · exact whole_row_is_listed_if_the_actual_equation_check_succeeds506 yes.2.2.1
        · exact whole_row_is_listed_if_the_actual_equation_check_succeeds506 yes.2.2.2
  | native l h f =>
    cases source : readG06NativeSourcePair499 s a p l h with
    | none => simp [checkG06MixedHead499,checkG06NativeHead499,source] at yes
    | some pair =>
      rcases pair with ⟨lo,hi⟩
      simp only [checkG06MixedHead499,checkG06NativeHead499,source,Bool.and_eq_true_iff] at yes
      have inRange := actual_origin_pair_has_two_in_range_indices506 source
      have task :
          (nativeFixedTaskAtIndices505 s a p l h).isSome = true := by
        simp [nativeFixedTaskAtIndices505,yes.1,source]
      obtain ⟨_,⟨d⟩⟩ := checked_g06_native_deep_retains_exact_model_free_binding499 yes.2
      let bound := 2*nativePatternMass504 (normalize p)+2
      have check := original_native_bool_accepts_at_pattern_bound506 d bound (Nat.le_refl _)
      refine ⟨.native l h bound,List.mem_append_right _
        (List.mem_flatMap.mpr ⟨l,List.mem_range.mpr inRange.1,
          List.mem_filterMap.mpr ⟨h,List.mem_range.mpr inRange.2,?_⟩⟩),?_⟩
      · simp [task,bound]
      · simpa [checkG06MixedHead499,checkG06NativeHead499,source,yes.1] using check

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
