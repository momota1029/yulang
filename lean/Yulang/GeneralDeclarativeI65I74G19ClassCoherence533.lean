import Yulang.GeneralDeclarativeI65I74G19OriginalClass533

set_option backward.isDefEq.respectTransparency false
namespace Yulang.MergedChild533
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalDemandMerging (SameOrigin Related SameInputs All₂)
open GeneralNominalRecursiveInspection (Origin)
open CommonNominalFullCarrier (subtype_trans)

theorem backed_same_named_input_is_symmetric533 {models : Assignment → Prop}
    {a b : Origin} (same : SameOrigin models a b) : SameOrigin models b a := by
  intro m fit
  obtain ⟨first,last,equal⟩ := same m fit
  refine ⟨last,first,?_⟩
  intro vb va hb ha
  exact ⟨(equal va vb ha hb).2,(equal va vb ha hb).1⟩

theorem backed_same_named_input_is_transitive533 {models : Assignment → Prop}
    {a b c : Origin} (first : SameOrigin models a b) (second : SameOrigin models b c) :
    SameOrigin models a c := by
  intro m fit
  obtain ⟨al,bl,p⟩ := first m fit
  obtain ⟨_,cl,q⟩ := second m fit
  refine ⟨al,cl,?_⟩
  intro va vc ha hc
  obtain ⟨v,hv⟩ := bl
  have vA := p va v ha hv
  have vC := q v vc hv hc
  exact ⟨subtype_trans vA.1 vC.1,subtype_trans vC.2 vA.2⟩

private theorem relatedSymm {models : Assignment → Prop} {a b}
    (h : Related models a b) : Related models b a := by
  obtain ⟨i,j,aa,bb,same⟩ := h
  exact ⟨j,i,bb,aa,backed_same_named_input_is_symmetric533 same⟩

private theorem relatedTrans {models : Assignment → Prop} {a b c}
    (h : Related models a b) (k : Related models b c) : Related models a c := by
  obtain ⟨i,j,aa,bb,ij⟩ := h
  obtain ⟨j',l,bb',cc,jl⟩ := k
  have both : j = j' := Option.some.inj (bb.symm.trans bb')
  subst j'
  exact ⟨i,l,aa,cc,backed_same_named_input_is_transitive533 ij jl⟩

private theorem all2Symm {models : Assignment → Prop} {xs ys}
    (h : All₂ (Related models) xs ys) : All₂ (Related models) ys xs := by
  induction h with
  | nil => exact .nil
  | cons hd tl ih => exact .cons (relatedSymm hd) ih

private theorem all2Trans {models : Assignment → Prop} {xs ys zs}
    (h : All₂ (Related models) xs ys) (k : All₂ (Related models) ys zs) :
    All₂ (Related models) xs zs := by
  induction h generalizing zs with
  | nil => cases k; exact .nil
  | cons hd tl ih =>
    cases k with
    | cons head rest => exact .cons (relatedTrans hd head) (ih rest)

theorem same_unnamed_inputs_on_a_common_original_model_family_are_symmetric533
    {roles models} {a b : GeneralNominalDemandMerging.Site roles}
    (h : SameInputs models a b) : SameInputs models b a :=
  ⟨h.1.symm,all2Symm h.2⟩

theorem same_unnamed_inputs_on_a_common_original_model_family_are_transitive533
    {roles models} {a b d : GeneralNominalDemandMerging.Site roles}
    (h : SameInputs models a b) (k : SameInputs models b d) : SameInputs models a d :=
  ⟨h.1.trans k.1,all2Trans h.2 k.2⟩

/-- A second already certified member sees the same class, but this
does not give its occurrence the right to replace the canonical
representative in the offered physical report. -/
theorem another_certified_member_has_exactly_the_same_input_class533
    {pre q} (c : OriginalClass533 pre q) {b : WhereAt533 c.frame} (has : b ∈ c.positions)
    (i : WhereAt533 c.frame) :
    i ∈ c.positions ↔
      SameInputs (inputModels533 pre) (c.view b).asOldSite (c.view i).asOldSite := by
  have bIn := (original_position_is_included_exactly_on_actual_input_ground533 c b).mp has
  rw [original_position_is_included_exactly_on_actual_input_ground533]
  exact ⟨same_unnamed_inputs_on_a_common_original_model_family_are_transitive533
    (same_unnamed_inputs_on_a_common_original_model_family_are_symmetric533 bIn),
    same_unnamed_inputs_on_a_common_original_model_family_are_transitive533 bIn⟩

end Yulang.MergedChild533
