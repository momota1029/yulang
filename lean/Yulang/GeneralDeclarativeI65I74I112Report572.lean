import Yulang.GeneralDeclarativeI65I74I112Repair572

/-! Independent report construction on an already elected, typed
source derivation. Recursion follows only physical where children. -/
namespace Yulang.GeneralDeclarativeI65.I72.I112Repair571
open CommonRoleOutermostResolver (Summarizes)
open StructuralWhere428 (namedTraceWrites428 namedForestWrites428)
open Check408 (Write encodedEventWrites)

mutual
def encodeSourceWrites572 {R s q t e} (trace : SourceTrace R s q t e) : List Write :=
  match trace with
  | .rootK2 _ => []
  | .other _ _ _ _ => []
  | .selected event _ _ _ children => encodedEventWrites event ++ encodeWhereWrites572 children
termination_by structural trace

def encodeWhereWrites572 {R s qs ts} (forest : WhereForest R s qs ts) : List Write :=
  match forest with
  | .nil => []
  | .cons one rest => encodeSourceWrites572 one ++ encodeWhereWrites572 rest
termination_by structural forest
end

theorem source_encoder_reads_exactly_the_original_literal_order572
    {R s q t e} (trace : SourceTrace R s q t e) :
    encodeSourceWrites572 trace = namedTraceWrites428 trace := by
  refine SourceTrace.rec (R := R) (s := s)
    (motive_1 := fun _ _ _ d => encodeSourceWrites572 d = namedTraceWrites428 d)
    (motive_2 := fun _ _ d => encodeWhereWrites572 d = namedForestWrites428 d)
    (motive_3 := fun _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ trace
  · intros; rfl
  · intros; rfl
  · intro _ _ _ e _ _ _ children _ ih
    change encodedEventWrites e ++ encodeWhereWrites572 children =
        encodedEventWrites e ++ namedForestWrites428 children
    rw [ih]
  · rfl
  · intro _ _ _ _ _ one rest a b
    change encodeSourceWrites572 one ++ encodeWhereWrites572 rest =
      namedTraceWrites428 one ++ namedForestWrites428 rest
    rw [a,b]
  · trivial
  · intros; trivial

/-- No separately supplied expected report. The same derived tree
provides the verdict children and the ordered literal writes. -/
def encodeElectedResult572 {R p} (actual : Elected R p) : Checker408.Result :=
  ⟨actual.tree,.selected actual.dictionary,encodeSourceWrites572 actual.trace⟩

theorem independently_encoded_result_is_the_frozen_result572 {R p} (actual : Elected R p) :
    encodeElectedResult572 actual = reportOf actual := by
  simp [encodeElectedResult572,reportOf,traceTape,
    source_encoder_reads_exactly_the_original_literal_order572]

def checkElectedResult572 {R p} (actual : Elected R p) (offered : Checker408.Result) : Bool :=
  checkReopenedResult572 (encodeElectedResult572 actual) offered

theorem elected_result_checker_reflects_exact_trace_and_children572 {R p}
    (actual : Elected R p) (offered : Checker408.Result) :
    checkElectedResult572 actual offered = true ↔
    offered.tree = actual.tree ∧ offered.verdict = .selected actual.dictionary ∧
      offered.writes = traceTape actual.trace := by
  rw [checkElectedResult572,independently_encoded_result_is_the_frozen_result572]
  exact result_check_is_exact_for_the_same_original_trace572 R p actual offered

end Yulang.GeneralDeclarativeI65.I72.I112Repair571
