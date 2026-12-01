import Yulang.GeneralDeclarativeI65I74G08OpenGeometryReplay519

set_option maxHeartbeats 34000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485
open Producer479 (Trail)

private theorem replay_original_open_geometry_list519
    {n p gd pos i a j} (s : @OriginalOpenStart519 n p gd pos i a j)
    (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (complete : CompletePalette486 p.old.state.core pos rel palette)
    (allow : Nat → CandidateVisitKey485 n → Bool)
    (visits : List (GeometricVisit486 p.old.state.core pos))
    (actual : ∀ v ∈ visits,
      Trail p.old.state.core pos rel s.site v.moves v.points v.last v.bit ∧
      v.moves ≠ [] ∧ originalSuffixPermitted487 (allow s.ordinal)
        (originalVisitAnchor487 a s.site) v.moves v.points = true)
    (wires : List (CandidatePathWire485 n))
    (compiled : visits.mapM (computeCandidatePacket486 palette a s.site) = some wires) :
    readOpenFootprint519 p gd pos rel i allow (visits.map (exactGeometryKey486 a s.site)) wires =
      some (visits.map GeometricVisit486.bit) := by
  induction visits generalizing wires with
  | nil =>
    cases Option.some.inj compiled
    rfl
  | cons first tail ih =>
    obtain ⟨sameTrail,proper,granted⟩ := actual first (List.mem_cons_self ..)
    obtain ⟨word,seen,compiledWord,view,ordinal,_,bit,anchor,moves,points,key⟩ :=
      a_computed_open_path_replays_without_altering_any_original_checkpoint519 s rel palette complete first sameTrail
    simp only [List.mapM_cons,compiledWord,bind,Option.bind] at compiled
    cases tailRun : tail.mapM (computeCandidatePacket486 palette a s.site) with
    | none => simp [tailRun] at compiled
    | some rest =>
      have e : word::rest = wires := Option.some.inj (by simpa [tailRun] using compiled)
      subst wires
      have notEmpty : word.trail.tail ≠ [] := by
        intro empty
        rw [empty] at moves
        exact proper moves.symm
      have can : originalSuffixPermitted487 (allow seen.origin.ordinal)
          (originalVisitAnchor487 word.headArgument seen.origin.site)
          (word.trail.tail.map Prod.fst) (word.trail.tail.map (fun pair => pair.2.which)) = true := by
        rw [ordinal,anchor,moves,points]
        exact granted
      have lower := ih (fun v present => actual v (List.mem_cons_of_mem _ present)) _ tailRun
      simp [readOpenFootprint519,←key,notEmpty,view,can,lower,bit,Option.bind]

theorem the_computed_open_footprint_replays_every_original_signed_geometry_without_losing_multiplicity519
    {n p gd pos i a j} (s : @OriginalOpenStart519 n p gd pos i a j)
    (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (complete : CompletePalette486 p.old.state.core pos rel palette)
    (allow : Nat → CandidateVisitKey485 n → Bool) {keys wires}
    (ran : compileScopedFootprint487 rel palette a s.site (allow s.ordinal) = some (keys,wires)) :
    ∃ bits, readOpenFootprint519 p gd pos rel i allow keys wires = some bits := by
  unfold compileScopedFootprint487 at ran
  rw [moving_prefix_checks_before_each_hop_preserves_the_exact_scoped_result487] at ran
  obtain ⟨visits,replayed,run⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨compiled,packed,done⟩ := Option.bind_eq_some_iff.mp run
  rcases Prod.mk.inj (Option.some.inj done) with ⟨rfl,rfl⟩
  let selected := visits.filter fun v => !v.moves.isEmpty
  have exacts : ∀ v ∈ selected, Trail p.old.state.core pos rel s.site v.moves v.points v.last v.bit ∧
      v.moves ≠ [] ∧ originalSuffixPermitted487 (allow s.ordinal)
        (originalVisitAnchor487 a s.site) v.moves v.points = true := by
    intro v selectedIt
    obtain ⟨atVisit,nonempty⟩ := List.mem_filter.mp selectedIt
    have properties := every_computed_suffix_stays_in_the_original_prior_authorized_domain487 _ _ _ v replayed atVisit
    have proper : v.moves ≠ [] := by
      intro e
      simp [e] at nonempty
    exact ⟨properties.1,proper,properties.2⟩
  exact ⟨_,replay_original_open_geometry_list519 s rel palette complete allow selected exacts _ packed⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
