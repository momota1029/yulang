import Yulang.GeneralDeclarativeI65I74G08OpenReceiptRoundtrip519

set_option maxHeartbeats 31000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485
open LiteralVisits473 (GuardedObservationInput Checkpoint)
open Producer479 (Site)
open TypedRootSafety482 (AllRootSafe requestRootCheck)

private theorem readAllFiniteOpenInputs519 {A B : Type} (f : A → Option B) (items : List A)
    (complete : ∀ a ∈ items, ∃ b, f a = some b) :
    ∃ out, items.mapM f = some out := by
  induction items with
  | nil => exact ⟨[],rfl⟩
  | cons top tail ih =>
    obtain ⟨b,found⟩ := complete top (List.mem_cons_self ..)
    obtain ⟨bs,got⟩ := ih (fun a present => complete a (List.mem_cons_of_mem _ present))
    exact ⟨b::bs,by simp [List.mapM_cons,found,got,Option.bind]⟩

theorem an_independently_guarded_open_start_has_a_finite_complete_scoped_plan519
    {n : Nat} {s : GeneralDeclarativeI65.State} {pos : Positions n}
    (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (complete : CompletePalette486 s pos rel palette) (a : Nat) (start : Site s pos)
    (allow : CandidateVisitKey485 n → Bool) (guard : GuardedObservationInput s pos rel start.index) :
    ∃ keys wires, compileScopedFootprint487 rel palette a start allow = some (keys,wires) := by
  obtain ⟨visits,listed⟩ := the_computed_original_palette_has_a_scoped_read_from_each_guarded_root487
      (allow := allow) complete (originalNodeBudget486 start.pattern) (originalVisitAnchor487 a start) start guard
  let use := visits.filter fun v => !v.moves.isEmpty
  have each : ∀ v ∈ use, ∃ w, computeCandidatePacket486 palette a start v = some w := by
    intro v chosen
    have old := (List.mem_filter.mp chosen).1
    have typed := (every_computed_suffix_stays_in_the_original_prior_authorized_domain487
      _ _ _ v listed old).1
    obtain ⟨wire,done,_,_,_,_,_,_⟩ :=
      direct_geometry_wire_computes_and_checks_the_same_original_signed_trail486 complete typed
    have packed : (⟨v.moves,v.points,v.last,v.bit⟩ : GeometricVisit486 s pos) = v := by cases v; rfl
    rw [packed] at done
    exact ⟨⟨a,wire⟩,by simp [computeCandidatePacket486,done]⟩
  obtain ⟨wires,formed⟩ := readAllFiniteOpenInputs519 (computeCandidatePacket486 palette a start) use each
  refine ⟨use.map (exactGeometryKey486 a start),wires,?_⟩
  unfold compileScopedFootprint487
  rw [moving_prefix_checks_before_each_hop_preserves_the_exact_scoped_result487,listed]
  simp [show (visits.filter fun v => !v.moves.isEmpty).mapM (computeCandidatePacket486 palette a start) =
    some wires from formed,Option.bind,use]

theorem every_independent_original_open_start_at_each_guarded_argument_makes_a_complete_plan519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (complete : CompletePalette486 p.old.state.core pos rel palette)
    (i : Nat) (allow : CandidateVisitKey485 n → Bool) (offset : Nat) (coords : List (Fin n))
    (guards : ∀ j ∈ coords, GuardedObservationInput p.old.state.core pos rel j)
    (starts : ∀ a j, coords[a]? = some j → Nonempty (OriginalOpenStart519 p gd pos i (offset+a) j)) :
    ∃ keys wires, compileOpenArguments519 p gd pos rel palette i allow offset coords = some (keys,wires) := by
  induction coords generalizing offset with
  | nil => exact ⟨[],[],rfl⟩
  | cons first rest ih =>
    obtain ⟨head⟩ := starts 0 first rfl
    have source : OriginalOpenStart519 p gd pos i offset first := head
    have reads := every_independent_original_open_start_reads_back_without_changing_its_three_coordinates519 source
    obtain ⟨keys,wires,firstPlan⟩ := an_independently_guarded_open_start_has_a_finite_complete_scoped_plan519
      rel palette complete offset source.site allow (guards first (List.mem_cons_self ..))
    have tail (a : Nat) (j : Fin n) (seen : rest[a]? = some j) :
        Nonempty (OriginalOpenStart519 p gd pos i (offset+1+a) j) := by
      have exact := starts a.succ j seen
      rwa [show offset+a.succ = offset+1+a by omega] at exact
    obtain ⟨other,later,next⟩ := ih (offset+1) (fun _ pos => guards _ (List.mem_cons_of_mem _ pos)) tail
    exact ⟨keys++other,wires++later,by simp [compileOpenArguments519,reads,firstPlan,next,Option.bind]⟩

theorem independent_open_source_starts_and_guarded_roots_supply_a_full_pre_election_receipt519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (allow : Nat → CandidateVisitKey485 n → Bool)
    (nonempty : coords ≠ [])
    (safe : AllRootSafe p.old.state.core pos (p.old.root.demand.arguments.map (·.lower)) coords)
    (guards : ∀ j ∈ coords, GuardedObservationInput p.old.state.core pos rel j)
    (starts : ∀ i : Fin (visible485 p).length, ∀ a j, coords[a]? = some j →
      Nonempty (OriginalOpenStart519 p gd pos i.val a j)) :
    ∃ receipt bits, produceOpenSignedReceipt519 p gd pos rel allow = some (coords,receipt) ∧
      readOpenSignedRoster519 p gd pos rel coords allow receipt = some bits := by
  obtain ⟨certificates,checked,rootCoords⟩ :=
    given_exact_old_guarded_safe_roots_the_computer_returns_all_in_same_order487 safe guards
  have guard : requestRootCheck p pos rel certificates = true :=
    computed_original_roots_pass_unmodified_ordered_request_root_check487 _ _ _ _ _ checked
  have length : coords.length = p.old.root.demand.arguments.length := by
    have raw := (all_checked_request_roots_carry_guards_and_exact_list_length487 guard).1
    rw [←rootCoords]
    simpa [List.length_map] using raw
  let palette := computedOriginalPalette486 p.old.state.core pos rel
  have whole : CompletePalette486 p.old.state.core pos rel palette :=
    real_existing_graph_finitely_computes_its_verified_optional_palette486 p.old.state.core pos rel
  have each : ∀ i ∈ List.range (visible485 p).length,
      ∃ out, compileOpenCandidate519 p gd pos rel palette coords allow i = some out := by
    intro i within
    let ix : Fin (visible485 p).length := ⟨i,List.mem_range.mp within⟩
    obtain ⟨⟨ord,d⟩,scope⟩ := no_visible_slot_is_lost_in_the_exact_roster485 p ix
    obtain ⟨a,as,atRoot⟩ := List.exists_cons_of_ne_nil nonempty
    have one := starts ix 0 a (by simp [atRoot])
    obtain ⟨source⟩ := one
    have seat := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr source.cell
    have head := congrArg Prod.snd (Option.some.inj (seat.symm.trans scope))
    have arity : d.head.length = p.old.root.demand.arguments.length := by
      change source.head.declaration = d at head
      rw [←head]
      exact source.arity
    obtain ⟨keys,wires,planned⟩ := every_independent_original_open_start_at_each_guarded_argument_makes_a_complete_plan519
      p gd pos rel palette whole i (allow ord) 0 coords guards (fun a j whereAt => by
        simpa only [Nat.zero_add] using starts ix a j whereAt)
    exact ⟨⟨ord,keys,⟨i,wires⟩⟩,by simp [compileOpenCandidate519,show rosterCell485 p i = some (ord,d) from scope,
      arity,length,planned,Option.bind]⟩
  obtain ⟨rows,computed⟩ := readAllFiniteOpenInputs519
    (compileOpenCandidate519 p gd pos rel palette coords allow) _ each
  let r : G05SignedReceipt489 n := ⟨certificates,rows.map fun e => (e.authoredOrdinal,e.packet)⟩
  have generated : produceOpenSignedReceipt519 p gd pos rel allow = some (coords,r) := by
    have active : certificates ≠ [] := by
      intro e
      apply nonempty
      simpa [e] using rootCoords.symm
    simp [produceOpenSignedReceipt519,checked,rootCoords,compileOpenRoster519,
      show (List.range (visible485 p).length).mapM (compileOpenCandidate519 p gd pos rel
        (computedOriginalPalette486 p.old.state.core pos rel) coords allow) = some rows from computed,
      active,r,Option.bind]
  obtain ⟨bits,replayed⟩ := any_computed_open_receipt_rechecks_all_original_roots_and_candidate_signs519 p gd pos rel allow generated
  exact ⟨r,bits,generated,replayed⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
