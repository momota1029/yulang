import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Raw601
import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Positive601

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
open SurfaceA2Goal594
open SurfaceA1Goal570 (key listKey labelKey returned rhsType receiverType itemType
  RootRow NamedItemRow RecRhsRow RecBinder)
open CommonNominalFullCarrier (nominal Ty Subtype Equivalent subtype_trans subtype_refl)
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl eqv_symm eqv_trans record_congr)
local notation "recTy" => CommonNominalFullCarrier.record

theorem regular_instantiation_models_every_original_raw_constraint
    {f : File} {q : Nat} {c : Call} {s : Scheme}
    (sc : SyntaxScope f) (pre : S2.ExactPrefix f q c s.originalPrefix)
    (roster : ∀ i r, (i,r) ∈ s.recs ↔ OriginRec f i r)
    (chosen : ExactItemRead f q c s.item) (params : Assignment) :
    GeneralDeclarativeHead320.Models (raw s) (instantiate s params) := by
  have callOwner := pre.1
  have itemValue : (instantiate s params (itemType q)).1 = itemAt params s.item := by
    simpa only [callOwner] using instantiate_item_reads_the_own_recipe s params
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a bad
    exact False.elim (List.not_mem_nil bad)
  · intro e mem
    change e ∈ s.originalPrefix.edges at mem
    have edge := (pre.2.2.2.2.1 _).mp mem
    rcases edge with ⟨i,r,orig,rfl⟩ | ⟨i,r,n,arg,_,orig,op,nameEq,eq₁ | eq₂⟩
    · change Subtype (instantiate s params (rhsType i)).1 (instantiate s params (returned i)).1
      rw [instantiate_rhs_uses_own_return_before_writes params roster orig,
        instantiate_return_finds_own_original_recipe params roster orig]
      exact closePositive_satisfies_the_one_way_record_bound _ _
    · subst e
      have current := active_alias_uses_the_same_item_recipe sc chosen orig op nameEq
      change Subtype (instantiate s params (returned i)).1 (instantiate s params (itemType q)).1
      rw [instantiate_return_finds_own_original_recipe params roster orig,itemValue,current]
      exact subtype_refl _
    · subst e
      have current := active_alias_uses_the_same_item_recipe sc chosen orig op nameEq
      change Subtype (instantiate s params (itemType q)).1 (instantiate s params (returned i)).1
      rw [instantiate_return_finds_own_original_recipe params roster orig,itemValue,current]
      exact subtype_refl _
  · intro e mem
    change e ∈ s.originalPrefix.equations at mem
    have eType := (actual_prefix_equation_iff pre).mp mem
    rcases eType with rfl | ⟨n,t,i,op,place,rfl⟩ | ⟨i,r,orig,rfl⟩
    · change Equivalent (instantiate s params (receiverType q)).1
        (nominal listKey [.inl (instantiate s params (itemType q)).1])
      have recValue := instantiate_receiver_reads_the_same_item s params
      rw [callOwner] at recValue
      rw [recValue,itemValue]
      exact eqv_refl _
    · have stamp := active_literal_uses_the_same_enum_recipe sc chosen op place
      change Equivalent (instantiate s params (itemType q)).1 (nominal (key i) [])
      rw [itemValue,stamp]
      exact eqv_refl _
    · change Equivalent (instantiate s params (rhsType i)).1
        (recTy (labelKey r.field) (instantiate s params (returned i)).1 .emptyRecord)
      rw [instantiate_rhs_uses_own_return_before_writes params roster orig,
        instantiate_return_finds_own_original_recipe params roster orig]
      exact eqv_refl _

theorem original_model_checks_written_record_before_the_return_bound
    {f : File} {q : Nat} {c : Call} {s : Scheme}
    (pre : S2.ExactPrefix f q c s.originalPrefix) {m : Assignment}
    (fit : GeneralDeclarativeHead320.Models (raw s) m) {i : Nat} {r : RecBinder}
    (orig : OriginRec f i r) :
    Equivalent (m (rhsType i)).1 (recTy (labelKey r.field) (m (returned i)).1 .emptyRecord) ∧
    Subtype (m (rhsType i)).1 (m (returned i)).1 := by
  have eq := (actual_prefix_equation_iff pre (e := RecRhsRow i r)).mpr
    (Or.inr (Or.inr ⟨i,r,orig,rfl⟩))
  have edge := (pre.2.2.2.2.1 (rhsType i,returned i)).mpr (Or.inl ⟨i,r,orig,rfl⟩)
  exact ⟨fit.2 _ eq,fit.1.2 _ edge⟩

theorem original_model_returns_a_postfixed_record_not_an_assumed_equality
    {f : File} {q : Nat} {c : Call} {s : Scheme}
    (pre : S2.ExactPrefix f q c s.originalPrefix) {m : Assignment}
    (fit : GeneralDeclarativeHead320.Models (raw s) m) {i : Nat} {r : RecBinder}
    (orig : OriginRec f i r) :
    Subtype (recTy (labelKey r.field) (m (returned i)).1 .emptyRecord) (m (returned i)).1 := by
  have ⟨equation,bound⟩ := original_model_checks_written_record_before_the_return_bound pre fit orig
  exact subtype_trans equation.2 bound

theorem original_model_handles_receiver_and_item_together
    {f : File} {q : Nat} {c : Call} {s : Scheme}
    (pre : S2.ExactPrefix f q c s.originalPrefix) {m : Assignment}
    (fit : GeneralDeclarativeHead320.Models (raw s) m) :
    Equivalent (m (receiverType q)).1 (nominal listKey [.inl (m (itemType q)).1]) := by
  have eq := (actual_prefix_equation_iff pre (e := RootRow q)).mpr (Or.inl rfl)
  exact fit.2 _ eq

theorem original_model_named_item_uses_its_ordinary_written_equation
    {f : File} {q : Nat} {c : Call} {s : Scheme}
    (pre : S2.ExactPrefix f q c s.originalPrefix) {m : Assignment}
    (fit : GeneralDeclarativeHead320.Models (raw s) m)
    {i n t} (choice : ExactItemRead f q c (.named i n t)) :
    Equivalent (m (itemType q)).1 (nominal (key i) []) := by
  have eq := (actual_prefix_equation_iff pre (e := NamedItemRow q i)).mpr
    (Or.inr (Or.inl ⟨n,t,i,choice.1,choice.2,rfl⟩))
  exact fit.2 _ eq

theorem original_model_recursive_item_and_return_remain_correlated
    {f : File} {q : Nat} {c : Call} {s : Scheme}
    (pre : S2.ExactPrefix f q c s.originalPrefix) {m : Assignment}
    (fit : GeneralDeclarativeHead320.Models (raw s) m)
    {i r} (choice : ExactItemRead f q c (.recursive i r)) :
    Equivalent (m (returned i)).1 (m (itemType q)).1 := by
  obtain ⟨src,earlier,a,op⟩ := choice
  have eq₁ := (pre.2.2.2.2.1 (returned i,itemType q)).mpr
    (Or.inr ⟨i,r,r.name,a,earlier,src,op,rfl,Or.inl rfl⟩)
  have eq₂ := (pre.2.2.2.2.1 (itemType q,returned i)).mpr
    (Or.inr ⟨i,r,r.name,a,earlier,src,op,rfl,Or.inr rfl⟩)
  exact ⟨fit.1.2 _ eq₁,fit.1.2 _ eq₂⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
