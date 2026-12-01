import Yulang.GeneralDeclarativeI65I74G08ReadyPairedUniqueness520

set_option maxHeartbeats 32000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarations (Declaration)
open CandidateTape485

/-- Independent meaning of a dispatch cell, without naming the chosen
finite proof path. For the guarded branch the data type already says
which actual source key, old guard and lower support were certified. -/
def OriginalPairedInputAt520 {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (ask : ExplicitOriginalRivalRequests520 p rows) {i ord d}
    (cell : OriginalRosterCell485 p i (ord,d)) : PairedAssessment520 s rows i ord d → Prop
  | .inl old => ask i ord d cell = some (.inl old)
  | .inr _ => ask i ord d cell = some (.inr ())

inductive IndependentlySuppliedPairedTape520 {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (ask : ExplicitOriginalRivalRequests520 p rows) :
    {i : Nat} → {ds : List Declaration} → ReadyPairedRoster520 s rows i ds → Prop where
  | nil : IndependentlySuppliedPairedTape520 ask .nil
  | cons {i ord d ds} {cell : OriginalRosterCell485 p i (ord,d)}
      {a : PairedAssessment520 s rows i ord d} {tail : ReadyPairedRoster520 s rows (i+1) ds}
      (here : OriginalPairedInputAt520 ask cell a)
      (rest : IndependentlySuppliedPairedTape520 ask tail) :
      IndependentlySuppliedPairedTape520 ask (.cons cell a tail)

theorem a_computed_paired_tape_is_independently_supplied_at_every_actual_source_cell520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation} {i ds}
    (ask : ExplicitOriginalRivalRequests520 p rows) (t : ReadyPairedRoster520 s rows i ds)
    (seen : readReadyPairedRoster520 s ask i ds = some t) :
    IndependentlySuppliedPairedTape520 ask t := by
  have reads := (a_paired_roster_roundtrips_iff_every_actual_visible_cell_has_its_same_explicit_assessment520
    s ask t).mp seen
  clear seen
  induction reads with
  | nil => exact .nil
  | @cons i ord d ds cell a rest atCell _ ih =>
    apply IndependentlySuppliedPairedTape520.cons _ ih
    cases a with
    | inr negative =>
      exact ((no_paired_mismatch_is_produced_by_an_omission_or_an_already_pending_original_assessment520
        s ask cell).2.2 negative atCell).1
    | inl previous =>
      obtain ⟨given,asked,tail⟩ := Option.bind_eq_some_iff.mp atCell
      cases given with
      | inl old =>
        have identity := Sum.inl.inj (Option.some.inj tail)
        subst old
        exact asked
      | inr u =>
        cases u
        cases made : produceReadyPairedNegative520 s cell <;> simp [made] at tail

/-- Semantics does not pick a particular physical proof path among
several guarded negatives for the same actual cell. The compiler can
pick its canonical route without changing any status seen by election. -/
theorem an_independently_certified_full_paired_tape_replays_with_exactly_the_same_election_summary520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation} {i ds}
    (ask : ExplicitOriginalRivalRequests520 p rows) (t : ReadyPairedRoster520 s rows i ds)
    (ready : IndependentlySuppliedPairedTape520 ask t) :
    ∃ produced, readReadyPairedRoster520 s ask i ds = some produced ∧ produced.summary = t.summary := by
  induction ready with
  | nil => exact ⟨.nil,rfl,rfl⟩
  | @cons i ord d ds cell a rest here complete ih =>
    obtain ⟨computed,tail,same⟩ := ih
    have atSource := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr cell
    cases a with
    | inl original =>
      have read := (no_paired_mismatch_is_produced_by_an_omission_or_an_already_pending_original_assessment520
        s ask cell).2.1 original here
      refine ⟨.cons cell (.inl original) computed,by simp [readReadyPairedRoster520,atSource,read,tail],?_⟩
      cases original <;> simp [ReadyPairedRoster520.summary,same]
    | inr known =>
      have has := (the_finite_paired_rival_producer_is_exact_on_the_actual_ready_I103_guarded_negative_relation520
        s cell).mpr ⟨known⟩
      obtain ⟨picked,proof⟩ := Option.isSome_iff_exists.mp has
      have read : readExplicitPairedAssmt520 s ask cell = some (.inr picked) := by
        change ask i ord d cell = some (.inr ()) at here
        simp [readExplicitPairedAssmt520,here,proof]
      exact ⟨.cons cell (.inr picked) computed,by simp [readReadyPairedRoster520,atSource,read,tail],
        by simp [ReadyPairedRoster520.summary,same]⟩

theorem the_paired_tape_raw_positions_have_the_exact_independent_roster_length520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation} {i ds}
    (t : ReadyPairedRoster520 s rows i ds) : t.summary.raw.length = ds.length := by
  induction t with
  | nil => rfl
  | cons seat a tail ih =>
    cases a with
    | inl previous => cases previous <;> simp [ReadyPairedRoster520.summary,ih]
    | inr negative => simp [ReadyPairedRoster520.summary,ih]

theorem every_original_position_keeps_the_same_paired_raw_ordinal520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation} {i ds}
    (t : ReadyPairedRoster520 s rows i ds) (j : Nat) {ord d}
    (listed : ds[j]? = some d) (seat : OriginalRosterCell485 p (i+j) (ord,d)) :
    t.summary.raw[j]? = some ord := by
  induction t generalizing j with
  | nil => simp at listed
  | @cons i raw x ds first a tail ih =>
    have head : (ReadyPairedRoster520.cons first a tail).summary.raw = raw :: tail.summary.raw := by
      cases a with
      | inr => rfl
      | inl previous => cases previous <;> rfl
    rw [head]
    cases j with
    | zero =>
      have same : x = d := by simpa using listed
      subst x
      have whereAt : raw = ord := congrArg Prod.fst (Option.some.inj
        (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr first).symm.trans
          ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr seat)))
      exact congrArg some whereAt
    | succ k =>
      have shifted : i+k.succ = (i+1)+k := by omega
      exact ih k (by simpa using listed) (shifted ▸ seat)

theorem independently_signed_bits_have_the_same_raw_order_as_the_paired_assessment_tape520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation} {recurs}
    (t : ReadyPairedRoster520 s rows 0 (visible485 p)) {bits : List (Nat × Bool)}
    (exact : G05ExactSignedRoster489 p recurs bits) :
    t.summary.raw = bits.map Prod.fst := by
  apply List.ext_getElem?
  intro j
  by_cases inside : j < (visible485 p).length
  · obtain ⟨ord,d,flag,cell,bit,_⟩ := exact.2 ⟨j,inside⟩
    have seat : OriginalRosterCell485 p (0+j) (ord,d) := by simpa only [Nat.zero_add] using cell
    rw [every_original_position_keeps_the_same_paired_raw_ordinal520 t j cell.1 seat,List.getElem?_map,bit]
    rfl
  · rw [List.getElem?_eq_none (by
      simpa only [the_paired_tape_raw_positions_have_the_exact_independent_roster_length520 t]
        using Nat.le_of_not_gt inside)]
    exact (List.getElem?_eq_none (by simpa only [List.length_map,exact.1] using Nat.le_of_not_gt inside)).symm

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
