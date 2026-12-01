import Yulang.GeneralDeclarativeI65I74GuardedSourceClashExact507
import Yulang.GeneralDeclarativeI65I74StreamingOriginalMixedRoster506

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open CandidateTape485
open GeneralDeclarations (Declaration)
open G06Scope498
open OpenTail414 (checkProjectedConstructor496 exactExpressionHead496)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralNominalCenteredHeadMatExpressions (translate)

def checkGuardedCandidateClash507 {p : FullProblem} (s : SourceLedger502 p) (i ord : Nat) : Bool :=
  (sourceClashKeySuperset503 s).any fun key =>
    decide (key.index = i ∧ key.ordinal = ord) && readGuardedSourceClash507 s key []

theorem guarded_candidate_clash_search_is_exact507
    {p : FullProblem} (s : SourceLedger502 p) (i ord : Nat) :
    checkGuardedCandidateClash507 s i ord = true ↔ HasGuardedCandidateClash507 s i ord := by
  simp only [checkGuardedCandidateClash507,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    checked_clash_receipt_exactly_iff_its_guarded_old_source_meaning507,HasGuardedCandidateClash507]
  constructor
  · rintro ⟨key,_,⟨a,b⟩,clash,_⟩
    exact ⟨key,a,b,clash⟩
  · rintro ⟨key,a,b,clash⟩
    exact ⟨key,all_real_source_clashes_have_keys_in_the_finite_pinned_original_catalogue503 s key clash.1,
      ⟨a,b⟩,clash,trivial⟩

def checkUnrestrictedCandidateClash507 {p : FullProblem} (s : SourceLedger502 p)
    (i ord : Nat) : Bool :=
  (sourceClashKeySuperset503 s).any fun key =>
    decide (key.index = i ∧ key.ordinal = ord) && checkIndependentClash503 s key

theorem unrestricted_candidate_clash_search_is_exact_for_negative_legacy_premise507
    {p : FullProblem} (s : SourceLedger502 p) (i ord : Nat) :
    checkUnrestrictedCandidateClash507 s i ord = true ↔ HasCandidateClash502 s i ord := by
  simp only [checkUnrestrictedCandidateClash507,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    the_computable_source_clash_test_is_exact_for_every_independent_ledger503,HasCandidateClash502]
  constructor
  · rintro ⟨key,_,⟨a,b⟩,clash⟩
    exact ⟨key,a,b,clash⟩
  · rintro ⟨key,a,b,clash⟩
    exact ⟨key,all_real_source_clashes_have_keys_in_the_finite_pinned_original_catalogue503 s key clash,
      ⟨a,b⟩,clash⟩

def checkIndependentSourceUnknownAt507 {p : FullProblem} (s : SourceLedger502 p)
    (d : Declaration) (i : Nat) : Bool :=
  let cur := p.old.state.core.current
  match p.old.root.demand.arguments[i]?, d.head[i]? with
  | some a,some pat =>
    match translate (authoredRegistry cur).constructors (interpretation cur.environment.source.snapshot) pat with
    | some e => (exactExpressionHead496 e).isSome && !(checkProjectedConstructor496 cur.ordinary s.table a.lower)
    | none => false
  | _,_ => false

theorem checked_unknown_at_one_source_position_is_exact_for_original_unbacked_test507
    {p : FullProblem} (s : SourceLedger502 p) (d : Declaration) (i : Nat) :
    checkIndependentSourceUnknownAt507 s d i = true ↔
      ∃ arg pat code, p.old.root.demand.arguments[i]? = some arg ∧ d.head[i]? = some pat ∧
        translate (authoredRegistry p.old.state.core.current).constructors
          (interpretation p.old.state.core.current.environment.source.snapshot) pat = some code ∧
        (exactExpressionHead496 code).isSome = true ∧
        ∀ tag, ¬ GeneralDeclarativeLowerKnown321.Knows (GeneralDeclarativeOrigins321.restriction s.backed) arg.lower tag := by
  cases aAt : p.old.root.demand.arguments[i]? <;> cases pAt : d.head[i]? <;>
    simp only [checkIndependentSourceUnknownAt507,aAt,pAt] <;> try simp
  rename_i a pat
  cases tr : translate (authoredRegistry p.old.state.core.current).constructors
    (interpretation p.old.state.core.current.environment.source.snapshot) pat
  · simp
  · rename_i e
    have h : (!checkProjectedConstructor496 p.old.state.core.current.ordinary s.table a.lower) = true ↔
        ∀ tag, ¬ GeneralDeclarativeLowerKnown321.Knows (GeneralDeclarativeOrigins321.restriction s.backed) a.lower tag := by
      rw [← g06_negative_lower_test_is_exact_for_independent_support498
        (independent_source_rows_supply_the_exact_G06_support_table502 s) a.lower]
      cases checkProjectedConstructor496 p.old.state.core.current.ordinary s.table a.lower <;> decide
    simp only [Bool.and_eq_true,Option.some.injEq,h]
    exact ⟨fun yes => ⟨e,rfl,yes⟩,fun ⟨z,eq,yes⟩ => eq.symm ▸ yes⟩

def checkIndependentSourceUnknown507 {p : FullProblem} (s : SourceLedger502 p) (d : Declaration) : Bool :=
  (List.range p.old.root.demand.arguments.length).any (checkIndependentSourceUnknownAt507 s d)

theorem original_unresolved_unbacked_source_test_is_computable507
    {p : FullProblem} (s : SourceLedger502 p) (d : Declaration) :
    checkIndependentSourceUnknown507 s d = true ↔ HasSourceUnknown502 s d := by
  simp only [checkIndependentSourceUnknown507,List.any_eq_true,List.mem_range,
    checked_unknown_at_one_source_position_is_exact_for_original_unbacked_test507,HasSourceUnknown502]
  constructor
  · rintro ⟨i,_,h⟩
    exact ⟨i,h⟩
  · rintro ⟨i,arg,pat,code,atArg,h⟩
    exact ⟨i,(List.getElem?_eq_some_iff.mp atArg).1,arg,pat,code,atArg,h⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
