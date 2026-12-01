import Yulang.GeneralDeclarativeI65I74G08OpenPlanRecheck519

set_option maxHeartbeats 34000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485
open LiteralVisits473 (Checkpoint)
open TypedRootSafety482 (requestRootCheck)

theorem concatenating_original_open_argument_lists_preserves_the_exact_order_of_signed_visits519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (i : Nat)
    (permit : Nat → CandidateVisitKey485 n → Bool)
    {k₁ k₂ w₁ w₂ b₁ b₂}
    (first : readOpenFootprint519 p gd pos rel i permit k₁ w₁ = some b₁)
    (rest : readOpenFootprint519 p gd pos rel i permit k₂ w₂ = some b₂) :
    readOpenFootprint519 p gd pos rel i permit (k₁++k₂) (w₁++w₂) = some (b₁++b₂) := by
  induction k₁ generalizing w₁ b₁ with
  | nil =>
    cases w₁ with
    | nil => cases Option.some.inj first; exact rest
    | cons => simp [readOpenFootprint519] at first
  | cons key keys ih =>
    cases w₁ with
    | nil => simp [readOpenFootprint519] at first
    | cons w ws =>
      by_cases exact : key = candidateVisitKey485 w ∧ w.trail.tail ≠ []
      · cases path : readOriginalOpenPath519 p gd pos rel i w with
        | none => simp [readOpenFootprint519,exact,path,Option.bind] at first
        | some checked =>
          let has := originalSuffixPermitted487 (permit checked.origin.ordinal)
            (originalVisitAnchor487 w.headArgument checked.origin.site)
            (w.trail.tail.map Prod.fst) (w.trail.tail.map (fun pair => pair.2.which))
          cases h : has with
          | false =>
            have flag : originalSuffixPermitted487 (permit checked.origin.ordinal)
                (originalVisitAnchor487 w.headArgument checked.origin.site)
                (w.trail.tail.map Prod.fst) (w.trail.tail.map (fun pair => pair.2.which)) = false := h
            simp [readOpenFootprint519,exact,path,Option.bind,flag] at first
          | true =>
            have flag : originalSuffixPermitted487 (permit checked.origin.ordinal)
                (originalVisitAnchor487 w.headArgument checked.origin.site)
                (w.trail.tail.map Prod.fst) (w.trail.tail.map (fun pair => pair.2.which)) = true := h
            cases ran : readOpenFootprint519 p gd pos rel i permit keys ws with
            | none => simp [readOpenFootprint519,exact,path,Option.bind,ran] at first
            | some bits =>
              have same : checked.sign::bits = b₁ := Option.some.inj
                (by simpa [readOpenFootprint519,exact,path,Option.bind,flag,ran] using first)
              subst b₁
              have next := ih ran
              simp [readOpenFootprint519,exact,path,Option.bind,flag,next]
      · simp [readOpenFootprint519,exact] at first

theorem compiled_open_arguments_replay_at_the_same_raw_ordinal_with_the_same_prefix_authority519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (complete : CompletePalette486 p.old.state.core pos rel palette)
    (i ord : Nat) (d : GeneralDeclarations.Declaration)
    (atSource : OriginalRosterCell485 p i (ord,d))
    (allow : Nat → CandidateVisitKey485 n → Bool) (offset : Nat) (coords : List (Fin n))
    {keys wires} (computed : compileOpenArguments519 p gd pos rel palette i (allow ord) offset coords = some (keys,wires)) :
    ∃ bits, readOpenFootprint519 p gd pos rel i allow keys wires = some bits := by
  induction coords generalizing offset keys wires with
  | nil =>
    rcases Prod.mk.inj (Option.some.inj computed) with ⟨rfl,rfl⟩
    exact ⟨[],rfl⟩
  | cons root tail ih =>
    obtain ⟨start,_,run⟩ := Option.bind_eq_some_iff.mp computed
    obtain ⟨⟨frontKeys,frontWires⟩,front,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨tailKeys,tailWires⟩,back,done⟩ := Option.bind_eq_some_iff.mp run
    rcases Prod.mk.inj (Option.some.inj done) with ⟨rfl,rfl⟩
    have slot := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr start.cell
    have ref := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr atSource
    have same : start.ordinal = ord := congrArg Prod.fst (Option.some.inj (slot.symm.trans ref))
    have front' : compileScopedFootprint487 rel palette offset start.site (allow start.ordinal) =
        some (frontKeys,frontWires) := by rwa [same]
    obtain ⟨bits,firstRead⟩ := the_computed_open_footprint_replays_every_original_signed_geometry_without_losing_multiplicity519
      start rel palette complete allow front'
    obtain ⟨last,tailRead⟩ := ih (offset+1) back
    exact ⟨bits++last,concatenating_original_open_argument_lists_preserves_the_exact_order_of_signed_visits519
      p gd pos rel i allow firstRead tailRead⟩

theorem each_compiled_open_candidate_checked_against_its_original_request_returns_one_signed_bit519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (complete : CompletePalette486 p.old.state.core pos rel palette)
    (coords : List (Fin n)) (allow : Nat → CandidateVisitKey485 n → Bool)
    (i : Nat) (c : ComputedOriginalCandidate486 n)
    (ran : compileOpenCandidate519 p gd pos rel palette coords allow i = some c) :
    ∃ (d : GeneralDeclarations.Declaration) (bit : Bool),
      OriginalRosterCell485 p i (c.authoredOrdinal,d) ∧ c.packet.visibleOrdinal = i ∧
      readOpenSignedLocal519 p gd pos rel palette coords allow c.authoredOrdinal d c.packet = some bit := by
  unfold compileOpenCandidate519 at ran
  cases seat : rosterCell485 p i with
  | none => simp [seat] at ran
  | some pair =>
    obtain ⟨ordinal,decl⟩ := pair
    simp only [seat,bind,Option.bind] at ran
    split at ran
    · rename_i arity
      cases args : compileOpenArguments519 p gd pos rel palette i (allow ordinal) 0 coords with
      | none => simp [args] at ran
      | some paths =>
        obtain ⟨keys,ws⟩ := paths
        have only : c = ⟨ordinal,keys,⟨i,ws⟩⟩ := (Option.some.inj (by simpa [args] using ran :
          some (⟨ordinal,keys,⟨i,ws⟩⟩ : ComputedOriginalCandidate486 n) = some c)).symm
        subst c
        have original := (roster_cell_reads_exactly_its_two_original_slots485 ..).mp seat
        obtain ⟨bits,checked⟩ := compiled_open_arguments_replay_at_the_same_raw_ordinal_with_the_same_prefix_authority519
          p gd pos rel palette complete i ordinal decl original allow 0 coords args
        have built : compileOpenCandidate519 p gd pos rel palette coords allow i = some ⟨ordinal,keys,⟨i,ws⟩⟩ := by
          have lengths := Bool.and_eq_true_iff.mp arity
          have first : decl.head.length = p.old.root.demand.arguments.length := of_decide_eq_true lengths.1
          have second : coords.length = p.old.root.demand.arguments.length := of_decide_eq_true lengths.2
          simp [compileOpenCandidate519,seat,first,second,args,Option.bind]
        exact ⟨decl,bits.any id,original,rfl,by
          simp [readOpenSignedLocal519,seat,built,checked,Option.bind]⟩
    · cases ran

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
