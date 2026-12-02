import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereExamples579
import Yulang.GeneralDeclarativeI65I74SurfaceS3SeedInput578

set_option maxHeartbeats 9000000
set_option maxRecDepth 15000

/-! A shallow ordinary observation is strictly weaker than recursive
head inference. This file proves a boundary for the exact original
prefix, not a policy to reject or select a recursive child. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
open SurfaceA1Goal570.Positive Third575
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeBounds319 (Bound)
open GeneralDeclarativeLowerKnown321 (Knows Tag)

def inReturnComponent (n : Nat) : Prop := n = returned 9 ∨ n = itemType 10

def thirdOrdinary : GeneralDeclarativeHead320.State := ⟨⟨[],thirdTypedPrefix.intervals⟩,thirdTypedPrefix.equations⟩

private theorem bound_preserves_return_component {a b : Nat}
    (h : Bound thirdOrdinary.normal a b) (inside : inReturnComponent a) :
    inReturnComponent b := by
  induction h with
  | @interval a b m =>
    change (a,b) ∈ [(37,36),(36,43),(43,36)] at m
    rcases (show (a,b) = (37,36) ∨ (a,b) = (36,43) ∨ (a,b) = (43,36) by simpa using m)
      with h | h | h
    · exact Or.inl ((congrArg Prod.snd h).trans rfl)
    · exact Or.inr ((congrArg Prod.snd h).trans rfl)
    · exact Or.inl ((congrArg Prod.snd h).trans rfl)
  | constraint m =>
    have empty : thirdOrdinary.normal.ordinary = [] := rfl
    rw [empty] at m
    exact False.elim (List.not_mem_nil m)
  | refl => exact inside
  | trans _ _ first second => exact second (first inside)

private theorem third_has_no_plain_variable_equation (a b : Nat) :
    (⟨a,.variable b⟩ : Equation) ∉ thirdOrdinary.equations := by
  change (⟨a,.variable b⟩ : Equation) ∉ [RootRow 10,RecRhsRow 9 Positive575.writtenLoop]
  intro m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with m | m
  · have e := congrArg Equation.right m
    contradiction
  · have e := congrArg Equation.right m
    contradiction

private theorem alias_preserves_return_component {a b : Nat}
    (h : GeneralDeclarativeLowerKnown321.Alias thirdOrdinary a b) (inside : inReturnComponent a) :
    inReturnComponent b := by
  induction h with
  | bounds forward _ => exact bound_preserves_return_component forward inside
  | forward m => exact False.elim (third_has_no_plain_variable_equation _ _ m)
  | backward m => exact False.elim (third_has_no_plain_variable_equation _ _ m)
  | trans _ _ first second => exact second (first inside)

/-- The third source does not lose the item slot, nor its binding to
loop's return. It lacks the reverse bound from the return component
to the distinct record-RHS slot in the original raw state. -/
theorem third_written_item_is_return_but_not_rhs :
    GeneralDeclarativeLowerKnown321.Alias thirdOrdinary (itemType 10) (returned 9) ∧
      Bound thirdOrdinary.normal (rhsType 9) (returned 9) ∧
      ¬ Bound thirdOrdinary.normal (returned 9) (rhsType 9) ∧
      ¬ GeneralDeclarativeLowerKnown321.Alias thirdOrdinary (itemType 10) (rhsType 9) := by
  refine ⟨.bounds (.interval ?_) (.interval ?_),.interval ?_,?_,?_⟩
  · change (43,36) ∈ [(37,36),(36,43),(43,36)]
    simp
  · change (36,43) ∈ [(37,36),(36,43),(43,36)]
    simp
  · change (37,36) ∈ [(37,36),(36,43),(43,36)]
    simp
  · intro h
    have bad := bound_preserves_return_component h (Or.inl rfl)
    change 37 = 36 ∨ 37 = 43 at bad
    simp at bad
  · intro h
    have bad := alias_preserves_return_component h (Or.inr rfl)
    change 37 = 36 ∨ 37 = 43 at bad
    simp at bad

theorem third_shallow_item_head_is_not_available (tag : Tag) :
    ¬ Knows thirdOrdinary (itemType 10) tag := by
  rintro ⟨row,m,h,_⟩
  have inside := alias_preserves_return_component h (Or.inr rfl)
  change row ∈ [RootRow 10,RecRhsRow 9 Positive575.writtenLoop] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · change 42 = 36 ∨ 42 = 43 at inside
    simp at inside
  · change 37 = 36 ∨ 37 = 43 at inside
    simp at inside

def seedOrdinary : GeneralDeclarativeHead320.State :=
  ⟨⟨[],Seed577.typedPrefix.intervals⟩,Seed577.typedPrefix.equations⟩

theorem seed_shallow_item_head_is_available :
    Knows seedOrdinary (itemType 10) (.nominal (key 0) 0) := by
  refine ⟨NamedItemRow 10 0,?_,GeneralDeclarativeLowerKnown321.alias_refl _,rfl⟩
  change NamedItemRow 10 0 ∈ [RootRow 10,NamedItemRow 10 0,RecRhsRow 9 Positive575.writtenLoop]
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem actual_third_lowering_has_the_exact_raw_obstruction :
    ∃ t p s, Emit574.emit thirdFile 10 = some t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some s ∧
      RawHandoff578.withWrittenRoot p s = some (RawHandoff578.atWrittenRoot p s 5) ∧
      InputCoordinates475.rawAt (RawHandoff578.atWrittenRoot p s 5) = thirdOrdinary := by
  obtain ⟨sc,hc⟩ := third_has_actual_syntax_and_call
  let t := Emit574.emittedTape thirdFile 10
  have ht := Emit574.executable_tape_has_every_original_field sc hc
  obtain ⟨p,s,lp,ep,ls,es⟩ := Lower578.exact_lower_of_source sc hc ht
  have hit : Items576.itemOrigin thirdFile 10 thirdCall = some (.earlierReturn 9 "loop" "n" 0) := by
    decide +kernel
  have other : Lower576.lower t = some thirdTypedPrefix := by
    rw [Coherence576.lower_exact_tape_read_formula ht,hit]
    rfl
  have same := Option.some.inj (lp.symm.trans other)
  have linked := RawHandoff578.old_source_context_after_unique_written_root ep es
    (show RootRole thirdFile thirdCall 5 "ShowPack" from rfl)
  refine ⟨t,p,s,rfl,lp,ls,linked.1,?_⟩
  change (⟨⟨[],s.intervals⟩,p.equations⟩ : GeneralDeclarativeHead320.State) = thirdOrdinary
  rw [es.originalIntervals,same]
  rfl

/-- In the actual old problem at the third call, no tuple of slot
numbers or correctly recovered where binder makes a shallow head
available. This is not a decision of any candidate or K2 query. -/
theorem actual_third_problem_cannot_observe_a_shallow_item_head :
    ∃ t p s, Emit574.emit thirdFile 10 = some t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some s ∧
      RawHandoff578.withWrittenRoot p s = some (RawHandoff578.atWrittenRoot p s 5) ∧
      ∀ tag, ¬ Knows (InputCoordinates475.rawAt (RawHandoff578.atWrittenRoot p s 5)) (itemType 10) tag := by
  obtain ⟨t,p,s,e,lp,ls,root,raw⟩ := actual_third_lowering_has_the_exact_raw_obstruction
  refine ⟨t,p,s,e,lp,ls,root,?_⟩
  rw [raw]
  exact third_shallow_item_head_is_not_available

/-- The two actual source files produce the same provisional where
receipt, but only the seed state can express an ordinary shallow
item head. A resolver must still read the authored value evidence. -/
theorem nominal_receipts_alone_cannot_determine_shallow_readiness
    (predict : List Receipt → Bool)
    (seedOK : ∀ xs, read (Emit574.emittedTape seedFile 10) = some xs →
      (predict xs = true ↔ ∃ tag, Knows seedOrdinary (itemType 10) tag))
    (thirdOK : ∀ xs, read (Emit574.emittedTape thirdFile 10) = some xs →
      (predict xs = true ↔ ∃ tag, Knows thirdOrdinary (itemType 10) tag)) : False := by
  have yes := (seedOK _ three_original_sources_erase_no_pending_where.1).mpr
    ⟨_,seed_shallow_item_head_is_available⟩
  obtain ⟨tag,bad⟩ := (thirdOK _ three_original_sources_erase_no_pending_where.2.2).mp yes
  exact third_shallow_item_head_is_not_available tag bad

/-- Exact diagnostic if a later phase only extends the ordinary bounds:
the record head becomes shallow-readable precisely when the reverse
bound is derivable. This is a conditional equivalence, not provision
of that bound or a replacement for inference. -/
theorem third_record_observation_iff_reverse_bound
    (s : GeneralDeclarativeHead320.State)
    (sameRows : s.equations = thirdOrdinary.equations)
    (itemReturn : Bound s.normal (itemType 10) (returned 9))
    (returnItem : Bound s.normal (returned 9) (itemType 10))
    (rhsReturn : Bound s.normal (rhsType 9) (returned 9)) :
    Knows s (itemType 10) (.record (labelKey "next")) ↔
      Bound s.normal (returned 9) (rhsType 9) := by
  have aliasBound : ∀ {a b}, GeneralDeclarativeLowerKnown321.Alias s a b → Bound s.normal a b := by
    intro a b h
    induction h with
    | bounds hab _ => exact hab
    | forward m =>
      rw [sameRows] at m
      exact False.elim (third_has_no_plain_variable_equation _ _ m)
    | backward m =>
      rw [sameRows] at m
      exact False.elim (third_has_no_plain_variable_equation _ _ m)
    | trans _ _ hab hbc => exact .trans hab hbc
  constructor
  · rintro ⟨row,m,ali,tag⟩
    rw [sameRows] at m
    change row ∈ [RootRow 10,RecRhsRow 9 Positive575.writtenLoop] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · change some (Tag.nominal listKey 1) = _ at tag
      cases Option.some.inj tag
    · exact .trans returnItem (aliasBound ali)
  · intro back
    refine ⟨RecRhsRow 9 Positive575.writtenLoop,?_,.bounds
      (.trans itemReturn back) (.trans rhsReturn returnItem),rfl⟩
    rw [sameRows]
    change RecRhsRow 9 Positive575.writtenLoop ∈ [RootRow 10,RecRhsRow 9 Positive575.writtenLoop]
    exact List.mem_cons_of_mem _ List.mem_cons_self

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
