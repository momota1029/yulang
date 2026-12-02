import Yulang.GeneralDeclarativeI65I74I112Raw572
import Yulang.GeneralDeclarativeI65I74I112Report572
import Yulang.GeneralDeclarativeI65I74G20G21Composition551
import Yulang.GeneralDeclarativeI65I74G20ProofTreeSound550

/-! A whole-window adapter downstream of one real named election.
The old full checker and its fixed interfaces are left intact. -/
namespace Yulang.GeneralDeclarativeI65.I72.I112Repair571
open Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (visible)
open Yulang.G21OriginalKind535 (Site)

/-- These are the original declared windows, not a subset chosen by
the report or a rescan of a replacement declaration. -/
def OriginalWindowRoster572 {R p} (elected : Elected R p) (ordinals : List Nat) : Prop :=
  elected.chosen.frame.decl.head.length = p.root.demand.arguments.length ∧
  ordinals = declaredWindowOrdinals p.state.core elected.chosen.frame.decl ∧
  ordinals ≠ []

def checkWindowRoster572 {R p} (elected : Elected R p) (ordinals : List Nat) : Bool :=
  decide (elected.chosen.frame.decl.head.length = p.root.demand.arguments.length) &&
  decide (ordinals = declaredWindowOrdinals p.state.core elected.chosen.frame.decl) &&
  decide (ordinals ≠ [])

theorem window_roster_is_exact_for_the_elected_declaration572 {R p}
    (elected : Elected R p) (ordinals : List Nat) :
    checkWindowRoster572 elected ordinals = true ↔ OriginalWindowRoster572 elected ordinals := by
  simp [checkWindowRoster572,OriginalWindowRoster572,and_assoc]

/-- Exact result separately from checking the proof tape at the same
visible ordinal. This never invokes an election computed from the
offered report. The ordinary and K2 interfaces remain the existing ones. -/
def checkElectedG20Whole572 {R p} (elected : Elected R p)
    (K : PositiveK2Boundary p.state.core) (U : G20OrdinarySupply)
    (offered : Checker408.Result) (tape : List G20WindowCell) : Bool :=
  checkElectedResult572 elected offered &&
    checkWindowRoster572 elected (tape.map G20WindowCell.ordinal) &&
    tape.all (checkActualNestedWindow551 p.state.core p.root elected.visibleOrdinal K U inspectFiniteG20)

/-- Fix the actual mixed row/basic checks rather than allow an
argument to redefine the semantics of an authored child. -/
def checkElectedG21Whole572 {R p} (elected : Elected R p)
    (K : PositiveK2Boundary p.state.core)
    (offered : Checker408.Result) (tape : List G21Cell) : Bool :=
  checkElectedResult572 elected offered &&
    checkWindowRoster572 elected (tape.map fun cell => cell.physical.ordinal) &&
    tape.all (checkWholeActualInput21 p.state.core p.root elected.visibleOrdinal scopedMixedPayloadSupply21 K)

theorem elected_G20_whole_result_and_windows_are_exact572 {R p}
    (elected : Elected R p) (K : PositiveK2Boundary p.state.core) (U : G20OrdinarySupply)
    (offered : Checker408.Result) (tape : List G20WindowCell) :
    checkElectedG20Whole572 elected K U offered tape = true ↔
      (offered.tree = elected.tree ∧ offered.verdict = .selected elected.dictionary ∧
        offered.writes = traceTape elected.trace) ∧
      OriginalWindowRoster572 elected (tape.map G20WindowCell.ordinal) ∧
      ∀ cell ∈ tape, ActualNestedWindow20 p.state.core p.root elected.visibleOrdinal K U cell := by
  simp only [checkElectedG20Whole572,Bool.and_eq_true_iff,checkActualNestedWindow551_exact
    _ _ _ _ _ _ finite_nested_tree_check_is_exact_with_budget_computed_from_the_explicit_certificate,
    elected_result_checker_reflects_exact_trace_and_children572,window_roster_is_exact_for_the_elected_declaration572,
    List.all_eq_true]
  exact and_assoc

theorem elected_G21_whole_result_and_actual_inputs_are_exact572 {R p}
    (elected : Elected R p) (K : PositiveK2Boundary p.state.core)
    (offered : Checker408.Result) (tape : List G21Cell) :
    checkElectedG21Whole572 elected K offered tape = true ↔
      (offered.tree = elected.tree ∧ offered.verdict = .selected elected.dictionary ∧
        offered.writes = traceTape elected.trace) ∧
      OriginalWindowRoster572 elected (tape.map fun cell => cell.physical.ordinal) ∧
      ∀ cell ∈ tape, ActualLocalPosition21 p.state.core p.root elected.visibleOrdinal K scopedMixedPayloadSupply21 cell := by
  simp only [checkElectedG21Whole572,Bool.and_eq_true_iff,
    one_actual_original_input_checks_its_full_mixed_position_boundary_exactly,
    elected_result_checker_reflects_exact_trace_and_children572,window_roster_is_exact_for_the_elected_declaration572,
    List.all_eq_true]
  exact and_assoc

theorem whole_G20_reconstructs_the_original_endpoints_in_every_old_fit572 {R p}
    (elected : Elected R p) (K : PositiveK2Boundary p.state.core) (U : G20OrdinarySupply)
    (offered : Checker408.Result) (tape : List G20WindowCell)
    (ok : checkElectedG20Whole572 elected K U offered tape = true)
    (cell : G20WindowCell) (here : cell ∈ tape)
    (m : GeneralDeclarativeI65.Model) (fit : GeneralDeclarativeI65.Fits p.state.core m) :
    ∃ a : Yulang.G21OriginalKind535.OriginalKindInput p.state.core p.root (cell.wire elected.visibleOrdinal),
      a.decl = elected.chosen.frame.decl ∧
      m.nativeSyntax a.input.lower = some a.left.endpoint ∧
      m.nativeSyntax a.input.upper = some a.right.endpoint ∧
      GeneralDeclarativeWitnessFullIntervals357.ContextDerives p.state.core.modes m.assignment false
        a.left.endpoint a.right.endpoint := by
  have original := ((elected_G20_whole_result_and_windows_are_exact572 elected K U offered tape).mp ok).2.2 cell here
  obtain ⟨a,lo,hi,meaning⟩ := the_fixed_nested_window_judgment_has_the_exact_original_meaning_in_every_fitting_model original m fit
  exact ⟨a,Option.some.inj (a.candidateAt.symm.trans elected.visibleAt),lo,hi,meaning⟩

/-- A mixed window does not just return a list of checks: every
accepted site has the original child at the chosen declaration and
the exact original pair of endpoints. Its meaning holds in every
model fitting the same source state. -/
theorem whole_G21_reconstructs_each_raw_child_at_the_elected_seat572 {R p}
    (elected : Elected R p) (K : PositiveK2Boundary p.state.core)
    (offered : Checker408.Result) (tape : List G21Cell)
    (ok : checkElectedG21Whole572 elected K offered tape = true)
    (cell : G21Cell) (here : cell ∈ tape) (site : Site) (atSite : site ∈ cell.physical.kinds) :
    ∃ raw wire, cell.payloads[site.ordinal]? = some wire ∧
      ∃ d : OriginalChild p.state.core p.root (cell.physical.wire elected.visibleOrdinal) site raw wire,
        d.input.decl = elected.chosen.frame.decl ∧
        ∀ m, GeneralDeclarativeI65.Fits p.state.core m →
          GeneralDeclarativeWitnessFullIntervals357.ContextDerivesArgument p.state.core.modes m.assignment
            (CommonRecursiveNominalIntervals.childContext false site.parameter)
            (CommonRecursiveNominalIntervals.effectiveParameter false site.parameter) d.left d.right := by
  obtain ⟨_,_,eachWindow⟩ := (elected_G21_whole_result_and_actual_inputs_are_exact572 elected K offered tape).mp ok
  obtain ⟨a,key,cs,written,_,_,_,arityL,arityR,_,_,witness⟩ := eachWindow cell here
  obtain ⟨raw,x,y,wire,mode,child,lo,hi,kindL,kindR,payloadAt,payload⟩ := witness site atSite
  let original : OriginalChild p.state.core p.root (cell.physical.wire elected.visibleOrdinal) site raw wire :=
    ⟨a,key,cs,written,mode,child,arityL,arityR,x,y,lo,hi,kindL,kindR,payload⟩
  have seat : a.decl = elected.chosen.frame.decl := Option.some.inj (a.candidateAt.symm.trans elected.visibleAt)
  refine ⟨raw,wire,payloadAt,original,seat,fun m fit => payload.elim ?_ ?_⟩
  · exact fun w => basic_slot_receipts_keep_real_literal_meaning_or_skip_only_declared_unused _ raw site x y wire w m
  · exact fun w => an_original_row_wire_is_sound_without_reinterpreting_a_value_at_the_same_number _ raw site x y wire w m fit

end Yulang.GeneralDeclarativeI65.I72.I112Repair571
