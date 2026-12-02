import Yulang.GeneralDeclarativeI65I74SurfaceS1SeedCoverage573
import Yulang.GeneralDeclarativeI65I74SurfaceS1SeedChildren573
import Yulang.GeneralDeclarativeI65I74SurfaceS1SeedLinks573

set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.ProbeExact573
open SurfaceA1Goal570.Positive
open Probe573

private instance childrenDec : DecidableRel (fun x y : Child => x.order < y.order) :=
  fun x y => inferInstanceAs (Decidable (x.order < y.order))

private instance linkDec : DecidableRel Link.before :=
  fun x y => inferInstanceAs (Decidable (x.address < y.address ∨
    (x.address = y.address ∧ x.target < y.target)))

/-- Concrete closed output witness for the seed file. This has no
general emitter and is not a proof of SurfaceS1Goal573. -/
theorem the_hand_addressed_seed_tape_satisfies_every_output_field :
    ExactTape seedFile 10 seedCall seedTapeProbe := by
  refine ⟨rfl,rfl,seed_probe_top_rows_have_two_way_coverage,?_,
    seed_probe_children_exact,rfl,seed_probe_registry_keeps_original_slot_and_impl,?_,
    seed_probe_has_every_original_lexical_reference,rfl,
    seed_probe_gap_bytes_are_all_actual_lf,seed_probe_reads_the_whole_literal_file.2.1,
    seed_probe_reads_the_whole_literal_file.1,⟨rfl,seed_probe_reads_the_whole_literal_file.2.2.2⟩⟩
  · decide +kernel
  · decide +kernel

theorem a_nonempty_real_file_satisfies_the_input_and_the_example_output :
    SyntaxScope seedFile ∧ CallAt seedFile 10 seedCall ∧ ExactTape seedFile 10 seedCall seedTapeProbe :=
  ⟨seed_scope,seed_call,the_hand_addressed_seed_tape_satisfies_every_output_field⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.ProbeExact573
