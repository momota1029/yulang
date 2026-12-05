import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Anchor653

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

/-- Assign one set to each authored head. Only identical physical windows
need agree. Different spellings do not make separate keys at one window,
and same spellings do not make separate windows equal. -/
def CoherentHeadRows (p : InputRead) (values : HeadRead → RowSet) : Prop :=
  ∀ h ∈ p.loaded, ∀ j ∈ p.loaded,
    (h.headerSite = j.headerSite ∨ h.binderSite = j.binderSite) → values h = values j

def FitsOriginalRows (p : InputRead) (actual : RowSet) (values : HeadRead → RowSet) : Prop :=
  subRow p.argument.body.seed actual ∧
  (∀ h ∈ p.loaded, subRow actual (values h)) ∧ CoherentHeadRows p values

/-- Exact projection of the whole source model set onto the actual argument
row and all authored head rows. The constraints are lower inclusions and
agreement only when two claims name the same tagged physical window. -/
theorem original_row_family_exact (p : InputRead) (actual : RowSet)
    (values : HeadRead → RowSet) :
    FitsOriginalRows p actual values ↔
    ∃ r, SourceRosterRows p r ∧ r (.argument p.argument.argumentSite) = actual ∧
      ∀ h ∈ p.loaded, r (.head h.headerSite) = values h ∧ r (.binder h.binderSite) = values h := by
  constructor
  · rintro ⟨lower,above,same⟩
    classical
    let mapSite (getSite : HeadRead → FileSite) (s : FileSite) : RowSet :=
      if known : ∃ h ∈ p.loaded, getSite h = s then values known.choose else actual
    have map_exact (siteOf : HeadRead → FileSite) (h : HeadRead) (mem : h ∈ p.loaded)
        (coh : ∀ j ∈ p.loaded, siteOf j = siteOf h → values j = values h) :
        mapSite siteOf (siteOf h) = values h := by
      have hist : ∃ j ∈ p.loaded, siteOf j = siteOf h := ⟨h,mem,rfl⟩
      unfold mapSite
      rw [dite_eq_left hist]
      exact coh hist.choose hist.choose_spec.1 hist.choose_spec.2
    let r : GlobalRows := fun k => match k with
      | .seed _ => p.argument.body.seed
      | .copiedSource _ | .argument _ => actual
      | .head s => mapSite HeadRead.headerSite s
      | .binder s => mapSite HeadRead.binderSite s
    have outputs : ∀ h ∈ p.loaded, r (.head h.headerSite) = values h ∧ r (.binder h.binderSite) = values h := by
      intro h m
      exact ⟨map_exact _ h m (fun j jmem hh => same j jmem h m (.inl hh)),
        map_exact _ h m (fun j jmem hh => same j jmem h m (.inr hh))⟩
    refine ⟨r,⟨⟨rfl,lower,rfl⟩,?_⟩,rfl,outputs⟩
    intro h m
    have h := outputs h m
    exact ⟨h.1.trans h.2.symm,h.1.symm ▸ above _ m⟩
  · rintro ⟨r,⟨⟨_,lower,src⟩,rows⟩,arg,hvals⟩
    have exactArg := src.symm.trans arg
    refine ⟨exactArg ▸ lower,?_,?_⟩
    · intro h m
      simpa only [arg,(hvals h m).1] using (rows h m).2
    · intro h hm j jm eq
      rcases eq with s | s
      · exact (hvals h hm).1.symm.trans ((congrArg (fun a => r (.head a)) s).trans (hvals j jm).1)
      · exact (hvals h hm).2.symm.trans ((congrArg (fun a => r (.binder a)) s).trans (hvals j jm).2)

/-- An exact tagged-graph version for all head envelopes simultaneously,
rather than a single satisfying assignment or an existential head match. -/
theorem row_family_exact_graph (p : InputRead) (actual : RowSet) (values : HeadRead → RowSet) :
    FitsOriginalRows p actual values ↔
    ∃ r, r (.seed p.argument.callbackSite) = p.argument.body.seed ∧
      GlobalModel (rosterFlows p) r ∧ r (.argument p.argument.argumentSite) = actual ∧
      ∀ h ∈ p.loaded, r (.head h.headerSite) = values h ∧ r (.binder h.binderSite) = values h := by
  simp only [original_row_family_exact,roster_model_exact,and_assoc]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
