import Yulang.GeneralDeclarativeI65I74OriginalCorrelationProducer507
import Yulang.GeneralDeclarativeI65I74G06OriginalLocation498

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)

/-- This sparse entry accepts an original frame, and checks the original
roster and the exact actual open occurrence using the old location reader.
It does not synthesize or authorize the frame. -/
def findCorrelationAtOriginalLocation507 (p : FullProblem)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (loc : G06Location498) :
    Option (G06OriginalSite498 p × List Nat) := do
  let a ← readG06OriginalLocation498 p f loc
  let tok ← findDeclaredCorrelationAtOriginalFrame507 a
  pure (a,tok)

theorem original_location_result_keeps_exact_site_and_checked_token507
    {p : FullProblem} {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {loc : G06Location498}
    {a : G06OriginalSite498 p} {tok : List Nat}
    (h : findCorrelationAtOriginalLocation507 p f loc = some (a,tok)) :
    readG06OriginalLocation498 p f loc = some a ∧ checkG06ExactCorrelationNat499 a tok = true := by
  change (Option.bind _ (fun s => Option.bind _ (fun t => some (s,t)))) = _ at h
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨hs,returned_original_correlation_packet_passes_unchanged_nat_checker507 ht⟩

theorem original_location_has_a_token_exactly_when_its_own_site_is_correlated507
    (p : FullProblem) (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (loc : G06Location498) :
    (findCorrelationAtOriginalLocation507 p f loc).isSome = true ↔
      ∃ site, readG06OriginalLocation498 p f loc = some site ∧ G06CorrelatedRead498 site := by
  constructor
  · intro h
    obtain ⟨⟨site,token⟩,found⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨read,ok⟩ := original_location_result_keeps_exact_site_and_checked_token507 found
    exact ⟨site,read,(g06_exact_nat_wire_is_an_unrestricted_original_correlation_iff499 site).mp ⟨token,ok⟩⟩
  · rintro ⟨a,ha,correlated⟩
    obtain ⟨token,ht⟩ := Option.isSome_iff_exists.mp
      ((constructive_original_correlation_at_fixed_frame_is_exact507 a).mpr correlated)
    simp [findCorrelationAtOriginalLocation507,ha,ht]

theorem exact_old_source_location_and_correlated_read_give_a_real_token507
    {p : FullProblem} (site : G06OriginalSite498 p) (corr : G06CorrelatedRead498 site) :
    ∃ token, findCorrelationAtOriginalLocation507 p site.frame site.location = some (site,token) := by
  obtain ⟨token,ht⟩ := Option.isSome_iff_exists.mp
    ((constructive_original_correlation_at_fixed_frame_is_exact507 site).mpr corr)
  exact ⟨token,by simp [findCorrelationAtOriginalLocation507,
    every_actual_open_site_is_returned_from_its_own_location498,ht]⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
