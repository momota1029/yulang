import Yulang.GeneralDeclarativeI65I74G07ReflexivePaddingRankScope512

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeHead320 (Equation Models)
open GeneralNominalCommonBridge (Assignment)
open CommonNominalFullCarrier (subtype_refl)
open GeneralDeclarativeGraphRows321 (observed shapeOf)

def isWrittenReflexiveAlias512 (e : Equation) : Bool :=
  match e.right with
  | .variable n => e.left == n
  | _ => false

def trimmableGraphRelationships512 (s : Raw511) : Raw511 :=
  {s with equations := s.equations.filter (fun e => !(isWrittenReflexiveAlias512 e))}

theorem exactly_the_literal_self_alias_rows_are_trimmed_from_the_auxiliary_graph512 (e : Equation) :
    isWrittenReflexiveAlias512 e = true ↔ ∃ n, e = ⟨n,.variable n⟩ := by
  rcases e with ⟨a,code⟩
  cases code <;> simp [isWrittenReflexiveAlias512] <;> exact eq_comm

private theorem self_or_kept_flat512 {s : Raw511} {a b : Nat}
    (row : (⟨a,.variable b⟩ : Equation) ∈ s.equations) :
    a = b ∨ (⟨a,.variable b⟩ : Equation) ∈ (trimmableGraphRelationships512 s).equations := by
  by_cases same : a = b
  · exact .inl same
  · exact .inr (List.mem_filter.mpr ⟨row,by simp [isWrittenReflexiveAlias512,beq_eq_false_iff_ne.mpr same]⟩)

theorem filtering_reflexive_rows_preserves_the_entire_mixed_directed_relation512
    (s : Raw511) (a b : Nat) :
    HybridBoundReach512 (trimmableGraphRelationships512 s) a b ↔ HybridBoundReach512 s a b := by
  constructor
  · intro r
    induction r with
    | ordinary bnd => exact .ordinary bnd
    | forward edge => exact .forward (List.mem_filter.mp edge).1
    | backward edge => exact .backward (List.mem_filter.mp edge).1
    | trans _ _ one two => exact .trans one two
  · intro r
    induction r with
    | ordinary bnd => exact .ordinary bnd
    | forward edge =>
      rcases self_or_kept_flat512 edge with rfl|kept
      · exact .ordinary (.refl _)
      · exact .forward kept
    | backward edge =>
      rcases self_or_kept_flat512 edge with rfl|kept
      · exact .ordinary (.refl _)
      · exact .backward kept
    | trans _ _ one two => exact .trans one two

theorem filtering_reflexive_source_rows_preserves_all_original_fitting_models512
    (s : Raw511) (m : Assignment) :
    Models (trimmableGraphRelationships512 s) m ↔ Models s m := by
  constructor
  · intro fit
    refine ⟨fit.1,?_⟩
    intro e used
    cases drop : isWrittenReflexiveAlias512 e with
    | false => exact fit.2 e (List.mem_filter.mpr ⟨used,by simp [drop]⟩)
    | true =>
      obtain ⟨n,rfl⟩ := (exactly_the_literal_self_alias_rows_are_trimmed_from_the_auxiliary_graph512 e).mp drop
      exact ⟨subtype_refl _,subtype_refl _⟩
  · intro fit
    exact ⟨fit.1,fun e h => fit.2 e (List.mem_filter.mp h).1⟩

theorem filtering_reflexive_source_rows_preserves_every_actual_literal_shape512 (s : Raw511) :
    observed (trimmableGraphRelationships512 s) = observed s := by
  funext a head
  apply propext
  constructor
  · rintro ⟨e,used,same⟩
    exact ⟨e,(List.mem_filter.mp used).1,same⟩
  · rintro ⟨e,used,same⟩
    refine ⟨e,List.mem_filter.mpr ⟨used,?_⟩,same⟩
    cases dropped : isWrittenReflexiveAlias512 ⟨a,e⟩ with
    | false => rfl
    | true =>
      have ⟨n,h⟩ := (exactly_the_literal_self_alias_rows_are_trimmed_from_the_auxiliary_graph512 _).mp dropped
      cases h
      cases same

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
