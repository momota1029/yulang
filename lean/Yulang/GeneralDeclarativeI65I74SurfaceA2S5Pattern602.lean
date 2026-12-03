import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Goal602

/-! For the finite pattern syntax actually emitted by the canonical A2
list/rigid heads, overlap does not depend on the item pattern or a
where/associated output. This is not the nominal semantic matcher on
arbitrary recursive types, nor the open-endpoint K2 inspection rule. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
open SurfaceA1Goal570 (key listKey)
open GeneralDeclarationPatterns (Pattern)

def isInstanceOfListHead (i : Nat) (head : Pattern) : Prop :=
  ∃ a : Nat → Pattern, (Pattern.app listKey [.var i]).subst a = head

theorem canonical_list_pattern_has_exactly_the_unary_list_instances
    (i : Nat) (head : Pattern) :
    isInstanceOfListHead i head ↔ ∃ item : Pattern, head = .app listKey [item] := by
  constructor
  · rintro ⟨assign,r⟩
    exact ⟨assign i,r.symm⟩
  · rintro ⟨item,rfl⟩
    exact ⟨fun _ => item,rfl⟩

theorem two_canonical_list_impl_heads_overlap_at_every_ordinary_item
    (a b : Nat) (item : Pattern) :
    isInstanceOfListHead a (.app listKey [item]) ∧
    isInstanceOfListHead b (.app listKey [item]) := by
  constructor <;> exact ⟨fun _ => item,rfl⟩

theorem written_rigid_enum_head_cannot_be_an_instance_of_the_list_pattern
    (i ordinal : Nat) : ¬ isInstanceOfListHead i (.app (key ordinal) []) := by
  intro fits
  obtain ⟨item,e⟩ := (canonical_list_pattern_has_exactly_the_unary_list_instances i _).mp fits
  cases e

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
