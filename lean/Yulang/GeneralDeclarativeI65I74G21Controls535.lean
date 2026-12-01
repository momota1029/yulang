import Yulang.GeneralDeclarativeI65I74G21LiteralWindow535
import Yulang.GeneralDeclarativeI65I74G21RigidScalar535
import Yulang.GeneralDeclarativeI65I74G21WholeKindTape535
import Yulang.GeneralDeclarativePriority321

set_option maxHeartbeats 4000000
namespace Yulang.G21OriginalKind535.Actual
open GeneralDeclarativeI65 (State)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeGraphRows321 (observed literal_head)
open GeneralDeclarativePriority321 (RootRecurs)
open GeneralDeclarativeLowerKnown321 (alias_refl)

def boolState : State := {s with origins := [
  {lo with endpoint := .nominal 9 [Fixture.row 5,Fixture.val 11,Fixture.row 12,scalarArgument .bool]},
  {hi with endpoint := .nominal 9 [Fixture.row 7,Fixture.val 14,Fixture.row 15,scalarArgument .bool]}]}
def second : OriginalKindWire := {ok with candidateOrdinal := 1}
def fullSingle : List InputKindCell := [⟨0,0,1,Fixture.complete⟩]

theorem actual_scalar_choice_comes_from_both_native_terms_and_written_primitive535 :
    checkOriginalScalar s q ok selected .int = true ∧
    checkOriginalScalar s q ok selected .bool = false ∧
    checkOriginalScalar s q second selected .bool = false ∧
    checkOriginalScalar boolState q second selected .bool = true ∧
    checkOriginalScalar boolState q ok selected .bool = false := by decide +kernel

theorem full_input_tape_checks_each_visible_candidate_without_electing_it535 :
    checkCandidateKindTape s q 0 fullSingle = true ∧ checkCandidateKindTape s q 1 fullSingle = true ∧
    checkCandidateKindTape s q 2 fullSingle = false ∧ checkCandidateKindTape s q 0 [] = false := by
  decide +kernel

def recursiveRow : Equation := ⟨1,.nominal 9 [.variable 1]⟩

def rawSelfLoop : State := {withRows with current := {withRows.current with ordinary :=
  {withRows.current.ordinary with equations := [recursiveRow]}}}

theorem actual_old_root_recurs_even_when_all_kind_receipts_pass535 :
    RootRecurs rawSelfLoop.current.ordinary q.demand ∧
      checkCandidateKindTape rawSelfLoop q 0 fullSingle = true ∧
      checkOriginalScalar rawSelfLoop q ok selected .int = true := by
  refine ⟨⟨⟨1,3,2⟩,List.mem_cons_self,?_⟩,by decide +kernel,by decide +kernel⟩
  refine ⟨1,1,⟨.nominal 9 [1],?_,List.mem_cons_self⟩,.refl 1,alias_refl 1⟩
  exact literal_head (s := rawSelfLoop.current.ordinary)
    (exp := .nominal 9 [.variable 1]) (show recursiveRow ∈ rawSelfLoop.current.ordinary.equations from List.mem_cons_self) rfl

end Yulang.G21OriginalKind535.Actual
