import Yulang.GeneralDeclarativeI65I74ShapeGuardedSourceClash504

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarations (Declaration)
open GeneralDeclarativeI65 (deep_heads_sound)
open CandidateTape485 (G05LocalMeaning487 G05LocalVerdict487 G05ExactLocalProtocol487
  OriginalRosterCell485 rosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open RetainedFull445 (FullProblem)
open G06Scope498

def ShapeScopedCandidateMismatch504 {p : FullProblem} (s : SourceLedger502 p)
    (i ord : Nat) (d : Declaration) : Prop :=
  OriginalRosterCell485 p i (ord,d) ∧
  ∃ key, key.index = i ∧ key.ordinal = ord ∧
    KnownClash502 s key ∧ ShapeExcludesNativeOnOriginal504 p key d

def checkShapeScopedCandidateMismatch504 {p : FullProblem} (s : SourceLedger502 p)
    (i ord : Nat) (d : Declaration) : Bool :=
  decide (rosterCell485 p i = some (ord,d)) &&
    (sourceClashKeySuperset503 s).any fun key =>
      decide (key.index = i ∧ key.ordinal = ord) &&
      readClashWithScope504 s (checkShapeExcludesNativeOnOriginal504 p) key []

theorem positive_candidate_search_is_exact_for_the_same_original_roster504
    {p : FullProblem} (s : SourceLedger502 p) (i ord : Nat) (d : Declaration) :
    checkShapeScopedCandidateMismatch504 s i ord d = true ↔ ShapeScopedCandidateMismatch504 s i ord d := by
  simp only [checkShapeScopedCandidateMismatch504,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
    roster_cell_reads_exactly_its_two_original_slots485,ShapeScopedCandidateMismatch504]
  have decode := an_exact_scope_guard_filters_only_the_original_typed_keys504 s _
    (the_shape_guard_is_exact_for_its_conservative_original_scope504 p)
  constructor
  · rintro ⟨roster,key,_,⟨ix,order⟩,received⟩
    obtain ⟨⟨clash,other,otherAt,guarded⟩,_⟩ := (decode key _).mp received
    have otherSame : OriginalRosterCell485 p i (ord,other) := by
      simpa only [ix,order] using otherAt
    have same : other = d := congrArg Prod.snd
      (Option.some.inj (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr otherSame).symm.trans
        ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr roster)))
    subst other
    exact ⟨roster,key,ix,order,clash,guarded⟩
  · rintro ⟨roster,key,ix,order,clash,guarded⟩
    have original : OriginalRosterCell485 p key.index (key.ordinal,d) := by
      simpa only [ix,order] using roster
    exact ⟨roster,key,all_real_source_clashes_have_keys_in_the_finite_pinned_original_catalogue503 s key clash,
      ⟨ix,order⟩,(decode key _).mpr ⟨⟨clash,d,original,guarded⟩,rfl⟩⟩

def shapeScopedMismatchMeaning504 {p : FullProblem} (s : SourceLedger502 p) : G05LocalMeaning487 :=
  fun i ord d v => v = .rigidMismatch ∧ ShapeScopedCandidateMismatch504 s i ord d

/-- A positive certificate entry only. None makes no claim about a
candidate's match, pending status or ambiguity. -/
def readShapeScopedMismatch504 {p : FullProblem} (s : SourceLedger502 p)
    (i ord : Nat) (d : Declaration) (token : List Nat) : Option G05LocalVerdict487 :=
  if token = [1] ∧ checkShapeScopedCandidateMismatch504 s i ord d = true
  then some .rigidMismatch else none

theorem the_partial_G05_positive_decoder_has_exact_scope_and_token504
    {p : FullProblem} (s : SourceLedger502 p) (i ord : Nat) (d : Declaration)
    (token : List Nat) (v : G05LocalVerdict487) :
    readShapeScopedMismatch504 s i ord d token = some v ↔
      token = [1] ∧ shapeScopedMismatchMeaning504 s i ord d v := by
  by_cases good : token = [1] ∧ checkShapeScopedCandidateMismatch504 s i ord d = true
  · rw [readShapeScopedMismatch504,ite_eq_left good,Option.some.injEq,shapeScopedMismatchMeaning504]
    have yes := (positive_candidate_search_is_exact_for_the_same_original_roster504 ..).mp good.2
    exact ⟨fun eq => ⟨good.1,eq.symm,yes⟩,fun h => h.2.1.symm⟩
  · rw [readShapeScopedMismatch504,ite_eq_right good]
    constructor
    · intro impossible; cases impossible
    · rintro ⟨tag,_,inside⟩
      exact False.elim (good ⟨tag,(positive_candidate_search_is_exact_for_the_same_original_roster504 ..).mpr inside⟩)

theorem the_partial_G05_positive_decoder_implements_the_existing_exact_protocol504
    {p : FullProblem} (s : SourceLedger502 p) :
    G05ExactLocalProtocol487 (readShapeScopedMismatch504 s) (shapeScopedMismatchMeaning504 s) := by
  exact ⟨fun i ord d token v yes => ((the_partial_G05_positive_decoder_has_exact_scope_and_token504 ..).mp yes).2,
    fun i ord d v yes => ⟨[1],(the_partial_G05_positive_decoder_has_exact_scope_and_token504 ..).mpr ⟨rfl,yes⟩⟩⟩

theorem the_same_scoped_candidate_mismatch_refutes_the_actual_old_model_head504
    {p : FullProblem} {s : SourceLedger502 p} {i ord : Nat} {d : Declaration}
    (selected : ShapeScopedCandidateMismatch504 s i ord d)
    (m : I72.Model) (fit : Fits p.old.state m) : ¬ ModelHead502 p m d := by
  obtain ⟨roster,key,iEq,oEq,clash,inside⟩ := selected
  have real : OriginalRosterCell485 p key.index (key.ordinal,d) := by
    simpa only [iEq,oEq] using roster
  exact an_original_clash_with_no_compatible_declared_head_refutes_that_model_head504 real clash
    (excluding_compatible_shape_need_not_exclude_all_native_windows504 inside) m fit

theorem the_guarded_mismatch_cannot_overlap_with_the_same_roster_rigid_match_in_an_old_fit504
    {p : FullProblem} {s : SourceLedger502 p} {i ord : Nat} {d : Declaration}
    (m : I72.Model) (fit : Fits p.old.state m)
    (selected : ShapeScopedCandidateMismatch504 s i ord d) :
    ¬ LocalVerdict502 s i ord d .rigidMatch := by
  rintro ⟨_,capture,headed⟩
  exact the_same_scoped_candidate_mismatch_refutes_the_actual_old_model_head504 selected m fit
    ⟨capture,deep_heads_sound headed m fit⟩

theorem an_accepted_positive_candidate_gives_model_evidence_for_the_actual_cell504
    {p : FullProblem} {s : SourceLedger502 p} {i ord : Nat} {d : Declaration} {token : List Nat}
    (packet : readShapeScopedMismatch504 s i ord d token = some .rigidMismatch)
    (m : I72.Model) (fit : FitsFull p.state m) :
    LocalModelEvidence502 s m i ord d .rigidMismatch := by
  have selected := ((the_partial_G05_positive_decoder_has_exact_scope_and_token504 ..).mp packet).2.2
  exact ⟨selected.1,the_same_scoped_candidate_mismatch_refutes_the_actual_old_model_head504 selected m fit.1⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
