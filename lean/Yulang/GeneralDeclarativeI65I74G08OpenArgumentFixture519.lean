import Yulang.GeneralDeclarativeI65I74G08OpenArgumentStart519

set_option maxHeartbeats 28000000
set_option maxRecDepth 45000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open ObservationRawAlias471 (ClassWire)
open CandidateTape485

def actualPlainReadyTable519 : CheckedTable literalPlainCore518.current :=
  ⟨[literalPlainDecl518],fun _ inRows =>
    (List.mem_singleton.mp inRows).symm ▸ literal_plain_declaration_is_ready_in_source_scope_even_with_a_nullary_where518⟩

def singletonOriginalClass519 (name : Nat) : ClassWire :=
  ⟨[(name,.same)],⟨(List.range 90).map (fun j => if j = name then 1 else 0),[1]⟩⟩

/-- Three entries suffice to read the source lower coordinate. On this
unchanged original fixture the lower payload has no graph definition,
so this is not an assertion of complete signed geometry. -/
def actualOpenStarterPositions519 : Positions 3 :=
  ⟨#v[⟨.logical 10,0⟩,⟨.logical 30,0⟩,⟨.rowPos 0 [],0⟩],
    [.variant fixtureTag517],#v[singletonOriginalClass519 10,singletonOriginalClass519 30,singletonOriginalClass519 10]⟩

def openPlainStarter519 (j : Fin 3) :=
  readOriginalOpenStart519 literalPlainProblem518 actualPlainReadyTable519 actualOpenStarterPositions519 0 0 j

theorem the_actual_open_start_reads_10_11_12_from_one_literal_original_slot519 :
    (openPlainStarter519 0).map (fun s => (s.ordinal,s.head.declaration.id,
      s.head.capture.lower,s.head.capture.center,s.head.capture.upper,s.site.index.val)) =
    some (0,81,10,11,12,0) := by decide +kernel

theorem the_open_start_cannot_replace_the_logical_lower_with_a_physical_alias_or_payload_coord519 :
    (openPlainStarter519 1).isSome = false ∧ (openPlainStarter519 2).isSome = false := by decide +kernel

theorem the_same_original_observation_does_not_become_a_point_to_pass_the_old_entry519 :
    (readOriginalArgumentStart486 literalPlainProblem518 actualPlainReadyTable519
      actualOpenStarterPositions519 0 0 0).isSome = false := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
