import Yulang.GeneralDeclarativeI65I74I107InvariantAmbientAudit552
import Yulang.GeneralDeclarativeI65I74G21MixedFixture535
import Init.Omega

namespace Yulang.I107FixedGoals550
open CommonRecursiveNominalIntervals (Bounds Endpoint)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives)
namespace OriginalMixed535
open Yulang.G21OriginalKind535.Fixture

private def mixedTailWindow552 (win : Bounds (Endpoint Nat)) : Endpoint Nat :=
  .nominal 9 [row 5,val 11,row 12,.inl win]

private theorem same_three_written_positions_and_checked_invariant_tail552
    {m : Assignment550} {a b : Bounds (Endpoint Nat)}
    (first : ContextDerives table m true a.lower a.upper)
    (second : ContextDerives table m true b.lower b.upper)
    (cross₁ : ContextDerives table m true a.lower b.upper)
    (cross₂ : ContextDerives table m true b.lower a.upper) :
    ContextDerives table m false (mixedTailWindow552 a) (mixedTailWindow552 b) := by
  exact .nominal (declaration := layout) (by rfl)
    (.cons (.covariantRow (Common.rowLe_refl _))
      (.cons (.unusedValue _ _ _) (.cons (.unusedRow _ _ _)
        (.cons (.invariantValue first second cross₁ cross₂) (.nil _)))))

private theorem mixed_point_can_move_to_the_extreme_tail_window552
    (m : Assignment550) (z : Core.PresenceGeneration.TyTerm Nat) :
    DeclaredSame table m (mixedTailWindow552 (.point (.ordinary z)))
      (mixedTailWindow552 (.interval bottomOrdinary552 topOrdinary552)) := by
  have point : ContextDerives table m true (.ordinary z) (.ordinary z) :=
    .ordinary (CommonNominalFullCarrier.subtype_refl _)
  have wide := (ordinary_extreme_endpoints_use_the_actual_kernel_comparison552 table m).2.2.1
  have above : ContextDerives table m true (.ordinary z) topOrdinary552 :=
    .ordinary (every_endpoint_value_is_below_full_carrier_top552 _)
  have below : ContextDerives table m true bottomOrdinary552 (.ordinary z) :=
    .ordinary (full_carrier_bottom_is_below_any_endpoint_value552 _)
  exact ⟨same_three_written_positions_and_checked_invariant_tail552 point wide above below,
    same_three_written_positions_and_checked_invariant_tail552 wide point below above⟩

theorem the_checked_four_position_mixed_fixture_reaches_every_variant_via_only_its_actual_used_tail552
    {m : Assignment550} {extra : Endpoint Nat → Endpoint Nat → Prop} {n : Nat}
    (cover : FixedModelQuotientCover551 table m extra n) (root : cover.support left) (tag : Nat) :
    cover.support (tagPoint552 tag) := by
  have wide := cover.same_stays root (mixed_point_can_move_to_the_extreme_tail_window552 m (.var 5))
  have back := mixed_point_can_move_to_the_extreme_tail_window552 m (tagTerm552 tag)
  have onPoint := cover.same_stays wide (show DeclaredSame table m _ _ from ⟨back.2,back.1⟩)
  have strict : ActiveNativeChild table (mixedTailWindow552 (.point (tagPoint552 tag))) (tagPoint552 tag) :=
    ActiveNativeChild.lower (key := 9) (i := 3) (p := valueInv)
      (xs := [row 5,val 11,row 12,.inl (.point (tagPoint552 tag))])
      (a := .point (tagPoint552 tag)) (ps := layout) rfl rfl rfl (by decide) rfl
  exact cover.strict_stays onPoint (.inl strict)

theorem the_checked_four_position_mixed_fixture_also_has_no_finite_ambient_cover552
    {m : Assignment550} {extra : Endpoint Nat → Endpoint Nat → Prop} {n : Nat}
    (cover : FixedModelQuotientCover551 table m extra n) (root : cover.support left) : False := by
  have every := the_checked_four_position_mixed_fixture_reaches_every_variant_via_only_its_actual_used_tail552 cover root
  let key := fun i : Nat => cover.key (tagPoint552 i)
  have inj : ∀ {i j : Nat}, key i = key j → i = j := by
    intro i j same
    have a := cover.to_repr (every i)
    have b := cover.to_repr (every j)
    change cover.key (tagPoint552 i) = cover.key (tagPoint552 j) at same
    rw [same] at a
    exact distinct_actual_variant_tags_do_not_share_an_ordinary_equality_run552
      (equality_runs_compose551 a (equality_runs_reverse551 b))
  let list := (List.range (n+1)).map key
  have unique : list.Nodup := by
    change ((List.range (n+1)).map key).Nodup
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp (fun ne eq => ne (inj eq)) List.nodup_range
  have len := List.Nodup.length_le_of_subset unique (fun x _ => List.mem_finRange x)
  simp [list] at len
  omega

end OriginalMixed535
end Yulang.I107FixedGoals550
