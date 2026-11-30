import Yulang.GeneralDeclarativeI65I74G21AutomaticGroundTable537
import Yulang.GeneralDeclarativeI65I74G21GroundedStarGraph537

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Request Model Fits)
open CommonRoleOutermostResolver (All₂)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions)

structure GroundedNativeView537 where
  data : FullNativeObservation537
  colors : List GroundColor537

def readGroundedNativeView537 (s : State) (q : Request) (w : OriginalKindWire)
    (tape : List Site) {n : Nat} (pos : Positions n) (root : Fin n) :
    Option GroundedNativeView537 := do
  let source ← readFullNativeObservation537 s q w tape pos root
  let colors ← discoverGroundTable537 s source.args
  pure ⟨source,colors⟩

theorem grounded_native_view_exists_exactly_when_complete_supported_authority_is_available537
    {s q w tape} {n : Nat} {pos : Positions n} {root : Fin n} :
    (∃ result, readGroundedNativeView537 s q w tape pos root = some result) ↔
      ∃ source, ExactFullNativeObservation537 s q w tape pos root source ∧
        ∀ a ∈ source.args, ∃ f, ExactGroundLeaf537 s a f := by
  constructor
  · rintro ⟨u,ok⟩
    obtain ⟨a,actual,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨cs,read,_⟩ := Option.bind_eq_some_iff.mp more
    exact ⟨a,full_native_observation_is_exact_without_dropping_any_original_slot537.mp actual,
      automatic_ground_table_has_full_relative_existence537.mp ⟨cs,read⟩⟩
  · rintro ⟨a,exact,all⟩
    have origin := full_native_observation_is_exact_without_dropping_any_original_slot537.mpr exact
    obtain ⟨cs,read⟩ := automatic_ground_table_has_full_relative_existence537.mpr all
    exact ⟨⟨a,cs⟩,by simp [readGroundedNativeView537,origin,read]⟩

theorem verified_view_keeps_every_source_kind_and_is_valid_in_one_common_model537
    {s q w tape} {n : Nat} {pos : Positions n} {root : Fin n} {out : GroundedNativeView537}
    (ok : readGroundedNativeView537 s q w tape pos root = some out) (m : Model) (fit : Fits s m) :
    out.colors.map GroundColor537.kind = out.data.args.map (fun a => a.typed.parameter.kind) ∧
      out.colors.length = out.data.frontier.actual.length ∧
      All₂ (GroundMeaning537 m) out.data.args out.colors := by
  obtain ⟨d,source,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨colors,ran,same⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj same
  obtain ⟨ws,_,read⟩ := Option.bind_eq_some_iff.mp ran
  have h := grounded_table_retains_all_kind_tags_and_meanings_in_one_fitted_model537 read m fit
  have lengths := congrArg List.length h.1
  have k := (every_read_observation_keeps_the_complete_authored_arity_and_order537 source).2
  have align : colors.length = d.args.length := by simpa only [List.length_map] using lengths
  exact ⟨h.1,align.trans k,h.2⟩

def GroundedNativeView537.structuralGraph (u : GroundedNativeView537) :
    CommonRoleRegularGraph.Graph (u.colors.length+1) :=
  groundStar537 u.data.frontier.key u.colors

end Yulang.G21OriginalKind535
