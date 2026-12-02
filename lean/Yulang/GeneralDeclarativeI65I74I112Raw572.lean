import Yulang.GeneralDeclarativeI65I74I112Repair572
import Yulang.GeneralDeclarativeI65I74G21ReadCompleteness550

namespace Yulang.GeneralDeclarativeI65.I72.I112Repair571
open GeneralDeclarationPatterns (Pattern)
open Yulang.G21OriginalKind535
open Yulang.I107FixedGoals550
open CommonRecursiveNominalIntervals (Argument)

private def payloadCheck572 (s : GeneralDeclarativeI65.State) (raw : Pattern) (site : Site)
    (a b : Argument Nat) (wire : List Nat) : Bool :=
  checkBasicPosition21 s raw site a b wire || checkOriginalCovariantRowSlot21 s raw site a b wire

private theorem payload_check_exact572 (s : GeneralDeclarativeI65.State) (raw : Pattern) (site : Site)
    (a b : Argument Nat) (wire : List Nat) :
    payloadCheck572 s raw site a b wire = true ↔
      basicPositionMeaning21 s raw site a b wire ∨ originalCovariantRowSlot21 s raw site a b wire := by
  simp only [payloadCheck572,Bool.or_eq_true,
    basic_unused_and_literal_slot_codes_are_exact_independent_of_the_other_positions,
    covariant_row_wire_reads_the_written_binder_and_the_exact_original_row_fact]

private def checkAtRead572 {s : GeneralDeclarativeI65.State} {q : Request} {loc : OriginalKindWire}
    (r : OriginalKindInput s q loc) (site : Site) (raw : Pattern) (wire : List Nat) : Bool :=
  match r.written with
  | .app key cs =>
    decide (cs[site.ordinal]? = some raw) &&
      checkSite s.current.environment s.modes key cs.length r.left.endpoint r.right.endpoint site &&
      (match atPosition key site.ordinal r.left.endpoint, atPosition key site.ordinal r.right.endpoint with
       | some a,some b => payloadCheck572 s raw site a b wire
       | _,_ => false)
  | _ => false

/-- Reads the physical author and endpoints. The offered pattern is
compared with the original child at this exact candidate and site before
testing the independently defined payload relation. -/
def checkOriginalChild572 : ChildCheck := fun s q loc site raw wire =>
  match readOriginalKindInput s q loc with
  | some r => checkAtRead572 r site raw wire
  | none => false

private theorem check_at_read_sound572 {s : GeneralDeclarativeI65.State} {q : Request} {loc : OriginalKindWire}
    (r : OriginalKindInput s q loc) (site : Site) (raw : Pattern) (wire : List Nat)
    (ok : checkAtRead572 r site raw wire = true) :
    Nonempty (OriginalChild s q loc site raw wire) := by
  cases authored : r.written with
  | app key cs =>
    have test := ok
    simp only [checkAtRead572,authored,Bool.and_eq_true_iff,decide_eq_true_eq] at test
    obtain ⟨mode,arityL,arityR,a,b,atL,atR,kindL,kindR⟩ := site_check_exact.mp test.1.2
    have p := test.2
    rw [atL,atR] at p
    exact ⟨⟨r,key,cs,authored,mode,test.1.1,arityL,arityR,a,b,atL,atR,kindL,kindR,
      (payload_check_exact572 s raw site a b wire).mp p⟩⟩
  | var n => simp [checkAtRead572,authored] at ok
  | record label fields tail => simp [checkAtRead572,authored] at ok
  | variant tag payload => simp [checkAtRead572,authored] at ok
  | join lhs rhs => simp [checkAtRead572,authored] at ok

theorem original_child_test_reflects_independent_raw_lowering572
    (s : GeneralDeclarativeI65.State) (q : Request) (loc : OriginalKindWire) (site : Site) (raw : Pattern) (wire : List Nat) :
    checkOriginalChild572 s q loc site raw wire = true ↔
      Nonempty (OriginalChild s q loc site raw wire) := by
  constructor
  · intro ok
    unfold checkOriginalChild572 at ok
    cases h : readOriginalKindInput s q loc with
    | none => simp [h] at ok
    | some r => exact check_at_read_sound572 r site raw wire (by simpa only [h] using ok)
  · rintro ⟨d⟩
    have read := every_independent_original_kind_receipt_is_read_by_the_original_reader d.input
    have siteTest : checkSite s.current.environment s.modes d.key d.children.length
        d.input.left.endpoint d.input.right.endpoint site = true :=
      site_check_exact.mpr ⟨d.mode,d.leftArity,d.rightArity,d.left,d.right,d.leftAt,d.rightAt,d.leftKind,d.rightKind⟩
    have payload := (payload_check_exact572 s raw site d.left d.right wire).mpr d.payload
    simp [checkOriginalChild572,read,checkAtRead572,d.written,d.originalChildAt,siteTest,d.leftAt,d.rightAt,payload]

theorem accepted_original_child_meaning_in_every_old_fit572
    (s : GeneralDeclarativeI65.State) (q : Request) (loc : OriginalKindWire) (site : Site) (raw : Pattern) (wire : List Nat)
    (ok : checkOriginalChild572 s q loc site raw wire = true) :
      ∃ decoded : OriginalChild s q loc site raw wire,
        ∀ m, GeneralDeclarativeI65.Fits s m →
          GeneralDeclarativeWitnessFullIntervals357.ContextDerivesArgument s.modes m.assignment
            (CommonRecursiveNominalIntervals.childContext false site.parameter)
            (CommonRecursiveNominalIntervals.effectiveParameter false site.parameter) decoded.left decoded.right := by
  obtain ⟨d⟩ := (original_child_test_reflects_independent_raw_lowering572 s q loc site raw wire).mp ok
  refine ⟨d,fun m fit => d.payload.elim ?_ ?_⟩
  · exact fun h => basic_slot_receipts_keep_real_literal_meaning_or_skip_only_declared_unused s raw site d.left d.right wire h m
  · exact fun h => an_original_row_wire_is_sound_without_reinterpreting_a_value_at_the_same_number s raw site d.left d.right wire h m fit

theorem original_raw_lowering_is_executable_and_exact572 : G21RawLowering :=
  ⟨checkOriginalChild572,original_child_test_reflects_independent_raw_lowering572,
    accepted_original_child_meaning_in_every_old_fit572⟩

theorem reopened_G21_checks_the_original_result_and_written_pattern572 : G21ExactResultAndRaw :=
  ⟨checkReopenedResult572,result_check_is_exact_for_the_same_original_trace572,
    original_raw_lowering_is_executable_and_exact572⟩

theorem full_original_repair_stage572 : OriginalRepairStage571 :=
  ⟨reopened_G13_preserves_the_actual_repetitions572,
    reopened_G14_preserves_the_same_prefit_model572,reopened_G16_checks_the_routes_at_that_frame572,
    reopened_G20_checks_the_original_ordered_result572,reopened_G21_checks_the_original_result_and_written_pattern572⟩

end Yulang.GeneralDeclarativeI65.I72.I112Repair571
