import Yulang.GeneralDeclarativeI65I74G09OriginalSourceTape522

set_option maxHeartbeats 47000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open WholeMerge517
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open CandidateTape485 (OriginalRosterCell485)

/-- A finite positive matcher at the original input frame. Do not read
the B6 atlas here: outcome requests are not part of candidate choice. -/
def readG09GroupedInput522 {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root)
    (ready : DeclarationReady (authoredRegistry p.old.state.core.current) f.decl)
    (i raw : Nat) (d : Declaration) (packets : List FrozenGroupWire521) :
      Option (GroupedG09Match522 s i raw d) := do
  if original : f.ordinal = raw ∧ f.decl = d then
    if counts : 0 < packets.length ∧ packets.length = p.old.root.demand.arguments.length ∧
        packets.length = f.decl.head.length then
      let tape ← readOrderedFrozenGroups521 s f i 0 packets
      some ⟨f,original,ready,packets.map Prod.fst,
        by simpa only [List.length_map] using counts.1,
        by simpa only [List.length_map] using counts.2.1,
        by simpa only [List.length_map] using counts.2.2,tape⟩
    else none
  else none

theorem a_finite_grouped_input_reads_the_exact_original_frame_and_every_written_report522
    {p : FullProblem} {s : SourceLedger502 p}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    {ready : DeclarationReady (authoredRegistry p.old.state.core.current) f.decl}
    {i raw d packets} {g : GroupedG09Match522 s i raw d}
    (read : readG09GroupedInput522 s f ready i raw d packets = some g) :
    g.frame = f ∧ g.reports = packets.map Prod.fst := by
  unfold readG09GroupedInput522 at read
  split at read
  · split at read
    · cases found : readOrderedFrozenGroups521 s f i 0 packets with
      | none => simp [found,bind,Option.bind] at read
      | some tape =>
        simp only [found,bind,Option.bind] at read
        cases Option.some.inj read
        exact ⟨rfl,rfl⟩
    · contradiction
  · contradiction

theorem every_independent_grouped_candidate_has_finite_input_packets_without_any_B6_witness522
    {p : FullProblem} {s : SourceLedger502 p} {i raw d} (g : GroupedG09Match522 s i raw d) :
    ∃ (packets : List FrozenGroupWire521) (literal : GroupedG09Match522 s i raw d),
      packets.map Prod.fst = g.reports ∧
      readG09GroupedInput522 s g.frame g.ready i raw d packets = some literal ∧
      literal.frame = g.frame ∧ literal.reports = g.reports := by
  obtain ⟨packets,same,seen⟩ :=
    independently_attached_groups_admit_finite_packets_in_their_complete_written_argument_order521 g.tape
  obtain ⟨tape,readBack⟩ := Option.isSome_iff_exists.mp seen
  have sizes := congrArg List.length same
  simp only [List.length_map] at sizes
  have counts : 0 < packets.length ∧ packets.length = p.old.root.demand.arguments.length ∧
      packets.length = g.frame.decl.head.length :=
    ⟨sizes.symm ▸ g.nonempty,sizes.trans g.actualCount,sizes.trans g.writtenCount⟩
  have read : (readG09GroupedInput522 s g.frame g.ready i raw d packets).isSome = true := by
    simp only [readG09GroupedInput522,dite_eq_left g.original,dite_eq_left counts,readBack,bind,Option.bind,Option.isSome]
  obtain ⟨a,found⟩ := Option.isSome_iff_exists.mp read
  have original := a_finite_grouped_input_reads_the_exact_original_frame_and_every_written_report522 found
  exact ⟨packets,a,same,found,original.1,original.2.trans same⟩

/-- The author of a candidate cell chooses its actual evidence format.
A missing numeric group is no assessment; do not try a fallback or
invent an incompatibility after the decoder returns none. -/
def checkedGroupedG09Assessment522 {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root)
    (ready : DeclarationReady (authoredRegistry p.old.state.core.current) f.decl)
    (i raw : Nat) (d : Declaration) (_ : OriginalRosterCell485 p i (raw,d))
    (w : List FrozenGroupWire521) : Option (Assessment522 s i raw d) :=
  (readG09GroupedInput522 s f ready i raw d w).map .groupedMatch

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
