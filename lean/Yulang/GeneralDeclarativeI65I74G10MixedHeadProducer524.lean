import Yulang.GeneralDeclarativeI65I74G10NormalizedPlainProducer524
import Yulang.GeneralDeclarativeI65I74G10OriginalHeadCatalogue524
import Yulang.GeneralDeclarativeI65I74G09FiniteGroupedInput522

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open WholeMerge517
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open MergedAmbiguity522 (GroupedG09Match522 readG09GroupedInput522 G09OriginalReader522)
open GeneralDeclarations (Declaration)

def synthesizeOriginalGroup524 {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (vis i : Nat) : Option FrozenGroupWire521 :=
  (synthesizeNormalizedPlainGroup524 s f vis i).orElse fun _ => synthesizeNominalGroup524 s f vis i

theorem a_generated_group_packet_is_accepted_only_at_its_actual_physical_frame_argument524
    {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (vis i : Nat) (w : FrozenGroupWire521)
    (got : synthesizeOriginalGroup524 s f vis i = some w) :
    (readFrozenGroupAtFrame521 s f vis i w.1 w.2).isSome = true := by
  cases h : synthesizeNormalizedPlainGroup524 s f vis i with
  | none =>
    exact every_generated_nominal_group_replays_at_the_same_checked_original_frame524 s f vis i w
      (by simpa [synthesizeOriginalGroup524,h] using got)
  | some packet =>
    have same : packet = w := Option.some.inj (by simpa [synthesizeOriginalGroup524,h] using got)
    subst packet
    exact every_generated_normalized_plain_group_replays_at_its_same_original_frame524 s f vis i w h

theorem every_original_approved_group_is_found_by_one_of_the_two_computed_source_lanes524
    {p : FullProblem} {s : SourceLedger502 p} {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    {vis i r} (a : G08GroupAtFrame521 s f vis i r) :
    (synthesizeOriginalGroup524 s f vis i).isSome = true := by
  cases a with
  | plain visAt arg j same =>
    obtain ⟨w,found⟩ := Option.isSome_iff_exists.mp
      (every_independent_normalized_plain_group_has_a_computed_original_source_packet524 (.plain visAt arg j same))
    simp [synthesizeOriginalGroup524,found]
  | nominal visAt arg j same =>
    have nominal := every_independent_covariant_nominal_group_has_a_computed_source_packet524
      (.nominal (s := s) visAt arg j same)
    cases plain : synthesizeNormalizedPlainGroup524 s f vis i <;>
      simp [synthesizeOriginalGroup524,plain,nominal]

def synthesizeMixedGroupTape524 {p : FullProblem} (s : SourceLedger502 p)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) (vis : Nat) : Nat → Nat → Option (List FrozenGroupWire521)
  | _,0 => some []
  | i,n+1 => do
    let a ← synthesizeOriginalGroup524 s f vis i
    let rest ← synthesizeMixedGroupTape524 s f vis (i+1) n
    pure (a::rest)

theorem a_computed_mixed_tape_reads_back_all_original_group_slots_in_order524
    {p : FullProblem} (s : SourceLedger502 p) (f : AuthoredBodyFrame393 p.old.state.core p.old.root)
    (vis i n : Nat) (packets : List FrozenGroupWire521)
    (h : synthesizeMixedGroupTape524 s f vis i n = some packets) :
    packets.length = n ∧ (readOrderedFrozenGroups521 s f vis i packets).isSome = true := by
  induction n generalizing i packets with
  | zero =>
    have eq : [] = packets := Option.some.inj h
    subst packets
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨head,atHead,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail,atTail,eq⟩ := Option.bind_eq_some_iff.mp rest
    have same : head::tail = packets := Option.some.inj eq
    subst packets
    obtain ⟨size,later⟩ := ih (i+1) tail atTail
    obtain ⟨actual,found⟩ := Option.isSome_iff_exists.mp
      (a_generated_group_packet_is_accepted_only_at_its_actual_physical_frame_argument524 s f vis i head atHead)
    obtain ⟨others,readTail⟩ := Option.isSome_iff_exists.mp later
    rcases head with ⟨r,w⟩
    exact ⟨by simp [size],by simp [readOrderedFrozenGroups521,found,readTail]⟩

theorem an_independent_original_mixed_tape_synthesizes_at_every_actual_argument524
    {p : FullProblem} {s : SourceLedger502 p} {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    {vis i reports} (t : OrderedFrozenGroups521 s f vis i reports) :
    (synthesizeMixedGroupTape524 s f vis i reports.length).isSome = true := by
  induction t with
  | nil => rfl
  | cons a _ ih =>
    obtain ⟨head,actual⟩ := Option.isSome_iff_exists.mp
      (every_original_approved_group_is_found_by_one_of_the_two_computed_source_lanes524 a)
    obtain ⟨tail,later⟩ := Option.isSome_iff_exists.mp ih
    simp [synthesizeMixedGroupTape524,actual,later]

def synthesizeGroupedCandidate524 {p : FullProblem} (s : SourceLedger502 p)
    (f : PlainFrameInput524 p) (vis raw : Nat) (d : Declaration) : Option (GroupedG09Match522 s vis raw d) := do
  let packets ← synthesizeMixedGroupTape524 s f.frame vis 0 p.old.root.demand.arguments.length
  readG09GroupedInput522 s f.frame f.ready vis raw d packets

theorem every_independent_complete_grouped_input_checks_without_supplied_packet_numbers524
    {p : FullProblem} {s : SourceLedger502 p} {i raw d}
    (matchAt : GroupedG09Match522 s i raw d) :
    (synthesizeGroupedCandidate524 s ⟨matchAt.frame,matchAt.ready⟩ i raw d).isSome = true := by
  have covered := an_independent_original_mixed_tape_synthesizes_at_every_actual_argument524 matchAt.tape
  rw [matchAt.actualCount] at covered
  obtain ⟨wires,compiled⟩ := Option.isSome_iff_exists.mp covered
  obtain ⟨size,reads⟩ := a_computed_mixed_tape_reads_back_all_original_group_slots_in_order524
    s matchAt.frame i 0 p.old.root.demand.arguments.length wires compiled
  obtain ⟨tape,done⟩ := Option.isSome_iff_exists.mp reads
  have counts : 0 < wires.length ∧ wires.length = p.old.root.demand.arguments.length ∧
      wires.length = matchAt.frame.decl.head.length :=
    ⟨size.symm ▸ matchAt.actualCount ▸ matchAt.nonempty,size,
      size.trans (matchAt.actualCount.symm.trans matchAt.writtenCount)⟩
  simp only [synthesizeGroupedCandidate524,compiled,Bind.bind,Option.bind,
    readG09GroupedInput522,dite_eq_left matchAt.original,dite_eq_left counts,done,Option.isSome]

/-- The list supplies original typed frames, not per-argument numeric
witnesses. A miss on these supported formats is an unread candidate. -/
def readFromMixedFrameCatalogue524 {p : FullProblem} (s : SourceLedger502 p)
    (frames : List (PlainFrameInput524 p)) : G09OriginalReader522 s :=
  fun i raw d _ =>
    (frames.findSome? fun f => synthesizeGroupedCandidate524 s f i raw d).map
      MergedAmbiguity522.Assessment522.groupedMatch

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
