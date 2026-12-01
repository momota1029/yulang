import Yulang.GeneralDeclarativeI65I74G21CapturedEffectQuery545

/-! Reordering one finite list of already-authored visible views does not
change the old declarative model. This has nothing to do with role queue order. -/
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)
open GeneralDeclarativeI65 (State Model)

def withWrittenViews (s : State) (vs : List AuthoredNominal) : State :=
  { s with current := {s.current with visible := vs} }

def writtenViewsUnchanged (s : State) (vs : List AuthoredNominal) : Prop :=
  ∀ v, v ∈ s.current.visible ↔ v ∈ vs

theorem rescheduling_visible_views_preserves_the_original_models_in_the_same_value_frame
    (s : State) (vs : List AuthoredNominal) (same : writtenViewsUnchanged s vs)
    (seed m : Model) :
    ScopedFit s seed m ↔ ScopedFit (withWrittenViews s vs) seed m := by
  constructor
  · intro old
    exact ⟨⟨⟨old.1.1.1,fun v h => old.1.1.2 v ((same v).mpr h)⟩,old.1.2⟩,old.2⟩
  · intro now
    exact ⟨⟨⟨now.1.1.1,fun v h => now.1.1.2 v ((same v).mp h)⟩,now.1.2⟩,now.2⟩

theorem a_source_order_change_alone_does_not_make_an_original_row_counterexample_illegal
    (s : State) (vs : List AuthoredNominal) (same : writtenViewsUnchanged s vs)
    (seed : Model) (q : SourceQuery) :
    (∃ m, ScopedFit s seed m ∧ ¬ sourceQueryHolds q m) ↔
      ∃ m, ScopedFit (withWrittenViews s vs) seed m ∧ ¬ sourceQueryHolds q m := by
  constructor
  · rintro ⟨m,old,no⟩
    exact ⟨m,(rescheduling_visible_views_preserves_the_original_models_in_the_same_value_frame s vs same seed m).mp old,no⟩
  · rintro ⟨m,now,no⟩
    exact ⟨m,(rescheduling_visible_views_preserves_the_original_models_in_the_same_value_frame s vs same seed m).mpr now,no⟩

end Yulang.G21OriginalKind535.FixedEffect545
