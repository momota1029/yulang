import Yulang.GeneralDeclarativeI65I74G18ToG17532
import Yulang.GeneralDeclarativeI65I74G17BeforeElection531

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
open ExactUnfinished531 (PhysicalArgumentScopes531 ScopedIndependentReceipt531 readAfterRequiredHeads531
  G17_eligibility_does_not_replace_the_exact_G10_winner531)
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522)
open OriginalElection524 (Seat524 ExactG10Winner524)
open OriginalDefault526 (SelectedOutputFrame526)
open CandidateTape485 (PreElection485)

noncomputable abbrev successorProblem532 {R : SourcePrimitives} (pre : FullState)
    (root : OriginalCompleted532 R pre.base) (q : Request) : FullProblem :=
  ⟨completedPost532 pre root,q⟩

/-- A release opens only the exact prior G17/G10 reader. It changes
neither its book of actual candidates, signed veto, nor the unchanged
ordinary K2 before either read. The ledger and head scopes are for
the *same* successor, never the original state before the append. -/
noncomputable def readAfterCurrentRelease532
    {R R' : SourcePrimitives} {pre : FullState} {q : Request}
    {root : OriginalCompleted532 R pre.base} {out : OriginalCompletedOutput532 root}
    (port : OriginalPort532 pre q out) (rev : Nat) (ports : List ReleaseRecord532)
    (offered : ReleaseRecord532)
    {s : SourceLedger502 (successorProblem532 pre root q)}
    {a : ExactUnfinished531.PortAuthority531 pre.base}
    {arc : ExactUnfinished531.PhysicalSite531 → ExactUnfinished531.PhysicalSite531 → Prop}
    (scopes : PhysicalArgumentScopes531 R' (completedPost532 pre root) q a arc)
    (required : Fin q.demand.arguments.length → Bool)
    (reader : G09OriginalReader522 s) (gate : Option PreElection485) :
    Option ((seat : Seat524) × SelectedOutputFrame526 reader seat) :=
  if readOriginalPort532 (canonicalOriginalPort532 port) rev ports offered = .reopened then
    readAfterRequiredHeads531 scopes required reader gate else none

theorem completed_grant_never_substitutes_for_the_old_exact_candidate_and_required_heads532
    {R R' : SourcePrimitives} {pre : FullState} {q : Request}
    {root : OriginalCompleted532 R pre.base} {out : OriginalCompletedOutput532 root}
    (port : OriginalPort532 pre q out) (rev : Nat)
    {authorized : Prop}
    (ports : ExactPortCatalogue532 (canonicalOriginalPort532 port) rev authorized)
    (offered : ReleaseRecord532)
    {s : SourceLedger502 (successorProblem532 pre root q)}
    {a : ExactUnfinished531.PortAuthority531 pre.base}
    {arc : ExactUnfinished531.PhysicalSite531 → ExactUnfinished531.PhysicalSite531 → Prop}
    (scopes : PhysicalArgumentScopes531 R' (completedPost532 pre root) q a arc)
    (required : Fin q.demand.arguments.length → Bool)
    (reader : G09OriginalReader522 s) (gate : Option PreElection485)
    (seat : Seat524) (winner : SelectedOutputFrame526 reader seat) :
    readAfterCurrentRelease532 port rev ports.entries offered scopes required reader gate = some ⟨seat,winner⟩ ↔
      ¬ RootCycle pre.base q ∧ offered = (canonicalOriginalPort532 port).record rev ∧ authorized ∧
      (∀ i, required i = true → ScopedIndependentReceipt531 (scopes.scope i)) ∧
      ExactG10Winner524 reader gate seat := by
  have old := G17_eligibility_does_not_replace_the_exact_G10_winner531 scopes required reader gate seat winner
  have exact := original_port_reopening_reflects_current_supplied_authority532 _
    rev ports offered
  unfold readAfterCurrentRelease532
  split
  · rename_i current
    constructor
    · intro picked
      exact ⟨(exact.mp current).1,(exact.mp current).2.1,(exact.mp current).2.2,
        (old.mp picked).2.1,(old.mp picked).2.2⟩
    · rintro ⟨safe,_,_,heads,election⟩
      exact old.mpr ⟨safe,heads,election⟩
  · rename_i withheld
    constructor
    · intro h; cases h
    · rintro ⟨safe,eq,granted,_,_⟩
      exact (withheld (exact.mpr ⟨safe,eq,granted⟩)).elim

end Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
