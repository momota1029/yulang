import Yulang.GeneralDeclarativeI65I74G07PhysicalCatalogue509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open CandidateTape485 (rosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarationPatterns (normalize)

abbrev SiteAtFrame509 {p : FullProblem} (f : AuthoredBodyFrame393 p.old.state.core p.old.root) :=
  {a : OriginalResidualSite508 p // a.frame = f}

/-- Recover the original head argument under the selected frame's real
placement and capture function. A value-only placeholder frame never
enters this entry. -/
def readSiteInSelectedFrame509 {p : FullProblem} (f : AuthoredBodyFrame393 p.old.state.core p.old.root)
    (i j : Nat) : Option (SiteAtFrame509 (p := p) f) := do
  if r : rosterCell485 p i = some (f.ordinal,f.decl) then
    if hp : (f.decl.head[j]?).isSome then
      let pat := (f.decl.head[j]?).get hp
      if arg : (p.old.root.demand.arguments[j]?).isSome then
        let cap := (p.old.root.demand.arguments[j]?).get arg
        if cells : (readHeadFields508 (normalize pat)).isSome then
          let pair := (readHeadFields508 (normalize pat)).get cells
          if shape : pair.1 ≠ [] ∧ (pair.1.map Prod.fst).Nodup then
            some ⟨⟨f,i,(roster_cell_reads_exactly_its_two_original_slots485 ..).mp r,j,pat,
              (Option.some_get hp).symm,cap,(Option.some_get arg).symm,pair.1,pair.2,
              (read_head_fields_keeps_exact_written_order_and_binder508 ..).mp (Option.some_get cells).symm,
              shape.1,shape.2⟩,rfl⟩
          else none
        else none
      else none
    else none
  else none

theorem each_actual_selected_frame_site_has_the_same_physical_locator509
    {p : FullProblem} {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    (a : OriginalResidualSite508 p) (same : a.frame = f) :
    readSiteInSelectedFrame509 (p := p) f a.index a.headArgument = some ⟨a,same⟩ := by
  subst f
  have roster := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr a.roster
  have exactWritten := (read_head_fields_keeps_exact_written_order_and_binder508 ..).mpr a.decomposition
  simp [readSiteInSelectedFrame509,roster,a.headAt,a.inputAt,exactWritten,a.nonempty,a.distinct]

theorem selected_frame_locator_returns_exactly_the_requested_indices509
    {p : FullProblem} {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    (i j : Nat) (a : SiteAtFrame509 (p := p) f)
    (h : readSiteInSelectedFrame509 (p := p) f i j = some a) :
    a.val.index = i ∧ a.val.headArgument = j := by
  unfold readSiteInSelectedFrame509 at h
  split at h
  · split at h
    · try dsimp only at h
      split at h
      · try dsimp only at h
        split at h
        · try dsimp only at h
          split at h
          · cases Option.some.inj h
            exact ⟨rfl,rfl⟩
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
