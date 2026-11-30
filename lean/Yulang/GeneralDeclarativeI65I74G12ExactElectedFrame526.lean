import Yulang.GeneralDeclarativeI65I74G12ChildCatalogue526
import Yulang.GeneralDeclarativeI65I74G11SignedReportExact525

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526

open RetainedFull445 (FullProblem)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open SourceSupport502 (SourceLedger502)
open OriginalElection524
open OriginalExplicit525
open MergedAmbiguity522 (G09OriginalReader522)
open CandidateTape485

/-- The supported constructors live at the same elected seat. Neither
fallback on a different seat nor lexical output evidence enters election. -/
inductive SelectedOutputFrame526 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (seat : Seat524) where
  | grouped : ElectedExplicitFrame525 read seat → SelectedOutputFrame526 read seat
  | plain : ElectedPlainSyntax525 read seat → SelectedOutputFrame526 read seat

def SelectedOutputFrame526.frame {p s read seat}
    (out : @SelectedOutputFrame526 p s read seat) : AuthoredBodyFrame393 p.old.state.core p.old.root :=
  match out with
  | .grouped f => f.source.frame
  | .plain f => f.source.frame

theorem SelectedOutputFrame526.ready {p s read seat}
    (out : @SelectedOutputFrame526 p s read seat) :
    DeclarationReady (authoredRegistry p.old.state.core.current) out.frame.decl :=
  match out with
  | .grouped f => f.source.ready
  | .plain f => f.source.ready

theorem the_two_finite_source_lanes_cannot_both_describe_the_same_elected_seat526
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s} {seat : Seat524}
    (plain : ElectedPlainSyntax525 read seat) (grouped : ElectedExplicitFrame525 read seat) : False := by
  have pcell := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr plain.original
  have gcell := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr grouped.here
  have desc := Option.some.inj (pcell.symm.trans gcell)
  obtain ⟨r,d,atRaw,exact,body,seen⟩ := grouped
  dsimp only at desc
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj desc
  have same : read seat.visible plain.raw plain.decl atRaw = some (.originalMatch (.wholePlain plain.source)) :=
    plain.seen
  cases Option.some.inj (same.symm.trans seen)

def readOutputFrame526 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (seat : Seat524) : Option (SelectedOutputFrame526 read seat) :=
  ((readElectedExplicitFrame525 read seat).map .grouped).orElse
    (fun _ => (readElectedPlainSyntax525 read seat).map .plain)

theorem either_exact_source_frame_is_read_back_at_the_same_elected_address526
    {p : FullProblem} {s : SourceLedger502 p} {read : G09OriginalReader522 s} {seat : Seat524}
    (f : SelectedOutputFrame526 read seat) : readOutputFrame526 read seat = some f := by
  cases f with
  | grouped f => simp [readOutputFrame526,the_same_elected_source_frame_has_an_exact_read_before_any_B6_lookup525 f]
  | plain f =>
    have none : readElectedExplicitFrame525 read seat = none := by
      cases h : readElectedExplicitFrame525 read seat with
      | none => rfl
      | some g => exact False.elim (the_two_finite_source_lanes_cannot_both_describe_the_same_elected_seat526 f g)
    simp [readOutputFrame526,none,the_original_plain_head_is_read_back_before_compiling_its_outputs525 f]

def readSelectedOutputFrame526 {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485) :
    Option ((chosen : Seat524) × SelectedOutputFrame526 read chosen) := do
  let picked ← electPreflightFirst524 read gate
  let f ← readOutputFrame526 read picked
  pure ⟨picked,f⟩

theorem selected_output_frame_reflects_original_complete_head_election526
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    (gate : Option PreElection485) (chosen : Seat524) (f : SelectedOutputFrame526 read chosen) :
    readSelectedOutputFrame526 read gate = some ⟨chosen,f⟩ ↔ ExactG10Winner524 read gate chosen := by
  rw [←original_election_is_exactly_unique_matched_seat_of_complete_independent_list524]
  unfold readSelectedOutputFrame526
  rw [raw_and_signed_preflight_can_short_circuit_before_any_g10_assessment_without_changing_election524]
  constructor
  · intro ok
    obtain ⟨seat,h,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨body,_,eq⟩ := Option.bind_eq_some_iff.mp tail
    have same : seat = chosen := congrArg Sigma.fst (Option.some.inj eq)
    exact same ▸ h
  · intro ok
    simp [ok,either_exact_source_frame_is_read_back_at_the_same_elected_address526 f]

theorem explicit_and_default_compilation_does_not_bypass_a_real_raw_root_return526
    {p : FullProblem} {s : SourceLedger502 p} (read : G09OriginalReader522 s)
    (gate : Option PreElection485)
    (loops : GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand) :
    readSelectedOutputFrame526 read gate = none := by
  simp [readSelectedOutputFrame526,electPreflightFirst524,
    (OpenTail414.check_raw_demand_cycle_exact496 ..).mpr loops]

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526
