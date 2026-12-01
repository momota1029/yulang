import Yulang.GeneralDeclarativeI65I74OriginalG07G08SupplyGoal563
import Yulang.GeneralDeclarativeI65I74G07FiniteOriginalReportAnchor516

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)

/-- The observable report, with no captured-function or tree witness attached. -/
structure SelectedReportKey564 where
  key : G07Key508
  lo : EndpointShape508
  hi : EndpointShape508
  useKey : G07UseKey508
  report : Checker408.Result

def reportSlot564 (a b : Nat) : Nat := (a+b)*(a+b)+a

private theorem before_next_square564 (a b : Nat) :
    reportSlot564 a b < (a+b+1)*(a+b+1) := by
  let n := a+b
  change n*n+a < n.succ*n.succ
  have ha : a ≤ n := Nat.le_add_right _ _
  rw [Nat.succ_mul, Nat.mul_succ]
  omega

theorem reportSlot_inj564 (a b c d : Nat) (h : reportSlot564 a b = reportSlot564 c d) :
    (a,b) = (c,d) := by
  have sqA : (a+b)*(a+b) ≤ reportSlot564 a b := Nat.le_add_right _ _
  have sqC : (c+d)*(c+d) ≤ reportSlot564 c d := Nat.le_add_right _ _
  have same : a+b = c+d := by
    by_cases equal : a+b = c+d
    · exact equal
    · exfalso
      rcases Nat.lt_or_gt_of_ne equal with early | late
      · have e : a+b+1 ≤ c+d := early
        have w := Nat.mul_le_mul e e
        have u := before_next_square564 a b
        omega
      · have e : c+d+1 ≤ a+b := late
        have w := Nat.mul_le_mul e e
        have u := before_next_square564 c d
        omega
  unfold reportSlot564 at h
  rw [same] at h
  exact Prod.ext (by omega) (by omega)

private noncomputable def chosenPreorder564 {p : FullProblem} (s : SourceLedger502 p)
    (k : SelectedReportKey564) : List (PhysicalEvent509 p) :=
  letI := Classical.propDecidable
  if h : ExactResidualReport508 p s (.selected k.key k.lo k.hi k.useKey k.report) then
    originalEventPreorder509
      (Classical.choose
        (Classical.choose_spec
          (every_exact_selected_report_has_an_anchor_restored_from_its_finite_observed_coordinates516
            s k.key k.lo k.hi k.useKey k.report h))).tree
  else []

private theorem chosenPreorder_has_exact_anchor564 {p : FullProblem} (s : SourceLedger502 p)
    (k : SelectedReportKey564)
    (exactReport : ExactResidualReport508 p s (.selected k.key k.lo k.hi k.useKey k.report)) :
    ∃ a : OriginalSelectedWriteAnchor515 s k.key k.lo k.hi k.useKey k.report,
      chosenPreorder564 s k = originalEventPreorder509 a.tree := by
  unfold chosenPreorder564
  rw [dite_eq_left exactReport]
  exact ⟨_,rfl⟩

private noncomputable def partialInverse564 {A : Type} (code : A → Nat) (n : Nat) : Option A :=
  letI := Classical.propDecidable
  if h : ∃ a, code a = n then some (Classical.choose h) else none

private theorem partialInverse_exact564 {A : Type} (code : A → Nat)
    (inj : ∀ a b, code a = code b → a = b) (a : A) :
    partialInverse564 code (code a) = some a := by
  let h : ∃ b, code b = code a := ⟨a,rfl⟩
  unfold partialInverse564
  rw [dite_eq_left h]
  exact congrArg some (inj _ _ (Classical.choose_spec h))

private noncomputable def cellAtSharedSlot564 {p : FullProblem} (s : SourceLedger502 p)
    (code : SelectedReportKey564 → Nat) (i : Nat) : Option (PhysicalEvent509 p) := do
  let slot ← partialInverse564 (fun k : Nat × Nat => reportSlot564 k.1 k.2) i
  let report ← partialInverse564 code slot.1
  (chosenPreorder564 s report)[slot.2]?

/-- Exact same full request and slot for both projections. This proof-level
source has no claim to finite support or executable report discovery. -/
noncomputable def sharedReportSource564 {p : FullProblem} (s : SourceLedger502 p)
    (code : SelectedReportKey564 → Nat) : SeparateChosenInputs517 p :=
  letI := Classical.propDecidable
  ⟨fun q i => do
      let e ← cellAtSharedSlot564 s code i
      if h : e.1 = q then some (h ▸ chosenHeadInput517 (cellHeader517 e.2)) else none,
    fun q i => do
      let e ← cellAtSharedSlot564 s code i
      if e.1 = q then some (bodyWordsOf517 e.2.1.frame) else none⟩

private theorem expected_row_is_in_both_shared_columns564 {p : FullProblem} (s : SourceLedger502 p)
    (code : SelectedReportKey564 → Nat) (i : Nat) (row : PhysicalEvent509 p)
    (read : cellAtSharedSlot564 s code i = some row) :
    ReadsChosenPhysicalSlot517 (sharedReportSource564 s code) row := by
  exact ⟨i,by simp [sharedReportSource564,read],by simp [sharedReportSource564,read]⟩

/-- Giving exact report data faithful natural addresses suffices for the fixed
G07 producer; the source is chosen before the report. No assumption of
countability of head evidence, capture functions, or physical event proofs. -/
theorem shared_original_source_of_faithful_report_addresses564
    (code : SelectedReportKey564 → Nat)
    (inj : ∀ a b, code a = code b → a = b) :
    G07OriginalSplitSourceProducer517 := by
  intro _ p s
  refine ⟨sharedReportSource564 s code,?_⟩
  intro k lo hi uKey r exactReport
  let aKey : SelectedReportKey564 := ⟨k,lo,hi,uKey,r⟩
  obtain ⟨a,origin⟩ := chosenPreorder_has_exact_anchor564 s aKey exactReport
  refine ⟨a,?_⟩
  intro row seen
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp seen
  refine expected_row_is_in_both_shared_columns564 s code (reportSlot564 (code aKey) j) row ?_
  have slot := partialInverse_exact564 (fun k : Nat × Nat => reportSlot564 k.1 k.2)
    (fun x y e => reportSlot_inj564 x.1 x.2 y.1 y.2 e) (code aKey,j)
  unfold cellAtSharedSlot564
  rw [slot]
  simp [partialInverse_exact564 code inj aKey,origin,hj]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
