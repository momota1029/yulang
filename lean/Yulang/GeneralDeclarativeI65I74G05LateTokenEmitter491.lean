import Yulang.GeneralDeclarativeI65I74G05BareReceiptRoute491

namespace Yulang.GeneralDeclarativeI65.I72.CandidateTape485
open RetainedFull445 (FullProblem)
open GeneralDeclarations (Declaration)

abbrev G05LocalTokenEmitter491 := Nat → Nat → Declaration → G05LocalVerdict487 → Option (List Nat)

/-- A caller-provided emitter covers the same local verdict, rather than
defining or choosing the body's semantic classification. -/
def G05EmitterCoversDecodedVerdicts491 (test : G05LocalChecker487) (emit : G05LocalTokenEmitter491) : Prop :=
  ∀ i ord d data v, test i ord d data = some v →
    ∃ fresh, emit i ord d v = some fresh ∧ test i ord d fresh = some v

theorem independent_exact_g05_local_protocol_and_emitter_imply_decoded_coverage491
    {test : G05LocalChecker487} {emit : G05LocalTokenEmitter491} {meaning : G05LocalMeaning487}
    (protocol : G05ExactLocalProtocol487 test meaning)
    (emitter : ∀ i ord d v, meaning i ord d v →
      ∃ fresh, emit i ord d v = some fresh ∧ test i ord d fresh = some v) :
    G05EmitterCoversDecodedVerdicts491 test emit :=
  fun i ord d data v read => emitter i ord d v (protocol.1 i ord d data v read)

def emitG05OneLocalToken491 {n : Nat} (p : FullProblem) (emit : G05LocalTokenEmitter491)
    (i : Nat) (claim : G05CandidateRow487 n) : Option (Option (List Nat)) :=
  match claim.mark with
  | .requiredCycle => some none
  | .nonrecursive v => do
    let (ord,d) ← rosterCell485 p i
    if ord = claim.ordinal then
      let fresh ← emit i ord d v
      pure (some fresh)
    else none

def emitG05LocalTokenList491 {n : Nat} (p : FullProblem) (emit : G05LocalTokenEmitter491) :
    Nat → List (G05CandidateRow487 n) → Option (List (Option (List Nat)))
  | _,[] => some []
  | offset,head::tail => do
    let token ← emitG05OneLocalToken491 p emit offset head
    let later ← emitG05LocalTokenList491 p emit (offset+1) tail
    pure (token::later)

private theorem reemitting_a_matched_g05_row_checks_without_taking_observation_bytes_as_authority491
    {n : Nat} {p : FullProblem} {test : G05LocalChecker487} {emit : G05LocalTokenEmitter491} {i : Nat}
    {computed : ComputedOriginalCandidate486 n} {bit : Nat × Bool} {token : Option (List Nat)}
    {actual claim : G05CandidateRow487 n}
    (covers : G05EmitterCoversDecodedVerdicts491 test emit)
    (ran : readG05OneRow487 p test i computed bit token = some actual)
    (ordinal : claim.ordinal = actual.ordinal) (mark : claim.mark = actual.mark) :
    ∃ fresh, emitG05OneLocalToken491 p emit i claim = some fresh ∧
      readG05OneRow487 p test i computed bit fresh = some actual := by
  obtain ⟨d,whereAt,a,b,keys,index,classified⟩ :=
    new_g05_row_preserves_original_slot_signed_bit_observed_keys_and_actual_local_mark487 ran
  have cell := (roster_cell_reads_exactly_its_two_original_slots485 _ _ _).mpr whereAt
  have candidate : ∃ fresh, emitG05OneLocalToken491 p emit i claim = some fresh ∧
      readG05LocalMark487 test i actual.ordinal d bit.2 fresh = some actual.mark := by
    cases flag : actual.mark with
    | requiredCycle =>
      have sign := (a_local_k2_mark_is_exactly_a_checked_true_bit_and_no_local_selection_token487.mp
          (flag ▸ classified)).1
      exact ⟨none,by simp [emitG05OneLocalToken491,mark,flag],
        a_local_k2_mark_is_exactly_a_checked_true_bit_and_no_local_selection_token487.mpr ⟨sign,rfl⟩⟩
    | nonrecursive v =>
      rw [flag] at classified
      obtain ⟨sign,data,_,decoded⟩ :=
        a_local_nonrecursive_mark_requires_a_real_local_receipt_not_failed_read487.mp classified
      obtain ⟨fresh,emitted,checked⟩ := covers i actual.ordinal d data v decoded
      exact ⟨some fresh,by simp [emitG05OneLocalToken491,mark,flag,cell,ordinal,emitted],
        a_local_nonrecursive_mark_requires_a_real_local_receipt_not_failed_read487.mpr
          ⟨sign,fresh,rfl,checked⟩⟩
  obtain ⟨fresh,pushed,verified⟩ := candidate
  refine ⟨fresh,pushed,?_⟩
  unfold readG05OneRow487
  simp only [cell,bind,Option.bind]
  have check : (decide (actual.ordinal = bit.1) && decide (actual.ordinal = computed.authoredOrdinal) &&
      decide (i = computed.packet.visibleOrdinal)) = true := by
    simp only [decide_eq_true a,decide_eq_true b,decide_eq_true index,Bool.and_self]
  rw [ite_eq_left check,verified]
  exact congrArg some (by cases actual; simp_all)

theorem g05_ordered_local_reemission_preserves_the_exact_assembled_report_for_any_equivalent_claim491
    {n : Nat} {p : FullProblem} {test : G05LocalChecker487} {emit : G05LocalTokenEmitter491}
    {offset : Nat} {computed : List (ComputedOriginalCandidate486 n)}
    {signed : List (Nat × Bool)} {tokens : List (Option (List Nat))}
    {actual claimed : List (G05CandidateRow487 n)}
    (covers : G05EmitterCoversDecodedVerdicts491 test emit)
    (ran : readG05OrderedRows487 p test offset computed signed tokens = some actual)
    (equiv : g05ReportRowsEquivalent488 actual claimed = true) :
    ∃ fresh, emitG05LocalTokenList491 p emit offset claimed = some fresh ∧
      readG05OrderedRows487 p test offset computed signed fresh = some actual := by
  induction computed generalizing signed tokens actual claimed offset with
  | nil =>
    cases signed <;> cases tokens <;> simp_all [readG05OrderedRows487]
    cases claimed with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons c t => simp [g05ReportRowsEquivalent488] at equiv
  | cons c rest ih =>
    cases signed with
    | nil => simp [readG05OrderedRows487] at ran
    | cons bit bits =>
      cases tokens with
      | nil => simp [readG05OrderedRows487] at ran
      | cons token more =>
        cases here : readG05OneRow487 p test offset c bit token with
        | none => simp [readG05OrderedRows487,here] at ran
        | some one =>
          cases back : readG05OrderedRows487 p test (offset+1) rest bits more with
          | none => simp [readG05OrderedRows487,here,back,Option.bind] at ran
          | some later =>
            have same : one::later = actual := Option.some.inj
              (by simpa [readG05OrderedRows487,here,back,Option.bind] using ran)
            subst actual
            cases claimed with
            | nil => simp [g05ReportRowsEquivalent488] at equiv
            | cons want moreClaims =>
              have paired : g05ReportRowEquivalent488 one want = true ∧
                  g05ReportRowsEquivalent488 later moreClaims = true := Bool.and_eq_true_iff.mp equiv
              obtain ⟨h,_⟩ := Bool.and_eq_true_iff.mp paired.1
              obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
              obtain ⟨fresh,emitted,rechecked⟩ :=
                reemitting_a_matched_g05_row_checks_without_taking_observation_bytes_as_authority491
                  covers here (of_decide_eq_true x).symm (of_decide_eq_true y).symm
              obtain ⟨restTokens,restEmitted,restRechecked⟩ := ih back paired.2
              exact ⟨fresh::restTokens,by simp [emitG05LocalTokenList491,emitted,restEmitted,Option.bind],
                by simp [readG05OrderedRows487,rechecked,restRechecked,Option.bind]⟩

end Yulang.GeneralDeclarativeI65.I72.CandidateTape485
