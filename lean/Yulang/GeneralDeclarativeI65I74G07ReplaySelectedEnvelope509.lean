import Yulang.GeneralDeclarativeI65I74G07SelectedFrameLocator509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CommonRoleOutermostResolver (Dictionary)

structure CataloguedSelectedWire509 where
  visits : TreeCode509
  sources : PreparedSelectedWire509

def checkCataloguedSelected509 {p : FullProblem} (s : SourceLedger502 p)
    (read : ReadActualEvents509 p) (key : G07Key508) (lo hi : EndpointShape508) (u : G07UseKey508)
    (r : Checker408.Result) (w : CataloguedSelectedWire509) : Bool :=
  match replayOriginalTree509 read p.old.root w.visits with
  | none => false
  | some ⟨_,t⟩ =>
    match readSiteInSelectedFrame509 (p := p) t.frame key.index key.argument with
    | none => false
    | some site => checkPreparedSelected509 s site.val t site.property.symm key lo hi u r w.sources

def CataloguedRetainedSelection509 {p : FullProblem} (s : SourceLedger502 p)
    (table : ReadActualEvents509 p) (key : G07Key508) (lo hi : EndpointShape508) (u : G07UseKey508)
    (r : Checker408.Result) : Prop :=
  ∃ (d : Dictionary) (t : OriginalSelectedTree508 p p.old.root d) (a : OriginalResidualSite508 p),
    OriginalTreeAddressed509 table t ∧ t.frame = a.frame ∧ IndependentPreparedSelection509 s a t key lo hi u r

theorem selected_envelope_is_exact_for_the_independent_catalogued_retained_tree509 {p : FullProblem}
    (s : SourceLedger502 p) (read : ReadActualEvents509 p) (key : G07Key508)
    (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result) :
    (∃ w, checkCataloguedSelected509 s read key lo hi u r w = true) ↔
      CataloguedRetainedSelection509 s read key lo hi u r := by
  constructor
  · rintro ⟨w,ran⟩
    cases tree : replayOriginalTree509 read p.old.root w.visits with
    | none => simp [checkCataloguedSelected509,tree] at ran
    | some built =>
      obtain ⟨d,t⟩ := built
      cases found : readSiteInSelectedFrame509 (p := p) t.frame key.index key.argument with
      | none => simp [checkCataloguedSelected509,tree,found] at ran
      | some site =>
        exact ⟨d,t,site.val,
          a_replayed_tree_uses_only_exact_catalogue_events509 read p.old.root w.visits ⟨d,t⟩ tree,
          site.property.symm,
          (prepared_selected_checker_is_exact_for_the_given_original_candidate_tree509 s site.val t
            site.property.symm key lo hi u r).mp ⟨w.sources,by simpa [checkCataloguedSelected509,tree,found] using ran⟩⟩
  · rintro ⟨d,t,a,addressed,same,h⟩
    obtain ⟨visit,atTree⟩ := every_addressed_tree_replays_its_original_event_order509 read t addressed
    obtain ⟨src,ran⟩ := (prepared_selected_checker_is_exact_for_the_given_original_candidate_tree509 s a t
      same key lo hi u r).mpr h
    have keyEq := h.2.1
    have i : a.index = key.index := congrArg G07Key508.index keyEq
    have j : a.headArgument = key.argument := congrArg G07Key508.argument keyEq
    have atSite := each_actual_selected_frame_site_has_the_same_physical_locator509 a same.symm
    rw [i,j] at atSite
    exact ⟨⟨visit,src⟩,by simp [checkCataloguedSelected509,atTree,atSite,ran]⟩

theorem retained_catalogue_selection_is_sound_in_every_model_of_that_snapshot509 {p : FullProblem}
    (s : SourceLedger502 p) (read : ReadActualEvents509 p) (key : G07Key508)
    (lo hi : EndpointShape508) (u : G07UseKey508) (r : Checker408.Result)
    (wire : CataloguedSelectedWire509) (ran : checkCataloguedSelected509 s read key lo hi u r wire = true)
    (m : I72.Model) (fit : FitsFull p.state m) :
    ExactResidualEvidence508 p s m (.selected key lo hi u r) := by
  obtain ⟨d,t,a,_,same,src⟩ :=
    (selected_envelope_is_exact_for_the_independent_catalogued_retained_tree509 s read key lo hi u r).mp
      ⟨wire,ran⟩
  obtain ⟨w,found⟩ :=
    (prepared_selected_checker_is_exact_for_the_given_original_candidate_tree509 s a t same key lo hi u r).mpr src
  exact prepared_selected_checker_has_original_meaning_in_every_fit_of_the_same_state509 s a t same key
    lo hi u r w found m fit

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
