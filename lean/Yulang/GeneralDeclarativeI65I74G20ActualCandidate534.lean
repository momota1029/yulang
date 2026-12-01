import Yulang.GeneralDeclarativeI65I74G20ActualRawThree534

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Yulang.G20OriginalEnd534.ActualRawThree
open GeneralDeclarativeI65
open GeneralDeclarativePriority321 (RootRecurs)
open GeneralDeclarativeWitnessSignature349 (checked_signature)
open GeneralDeclarativeWitnessModeCoverage357 (declaration_exact)
open GeneralDeclarativeI65.I72.List410 (exact_escape_refutes_raw_root_K2410)

theorem exact_only_visible : visible s root = [decl] := by decide +kernel

def originalCandidate : AuthoredCandidate s root decl :=
  ⟨by rw [exact_only_visible]; exact List.mem_cons_self,
    (declaration_exact _ _).mp (by decide +kernel),
    checked_signature (by decide +kernel),originalSourceHead⟩

def actualOldTape : CandidateTape s root (visible s root) :=
  exact_only_visible.symm ▸ .next (.matched originalCandidate) .nil

theorem no_old_root_cycle_on_the_actual_lower_demand :
    ¬ RootRecurs raw root.demand := by
  rintro ⟨a,atRoot,recur⟩
  change a ∈ [asked] at atRoot
  have same := List.mem_singleton.mp atRoot
  subst a
  exact exact_escape_refutes_raw_root_K2410 (w := escape 1 [11,12,35]) (by decide +kernel) recur

theorem the_original_three_level_authored_declaration_is_in_the_complete_old_tape :
    TapedMatch s root actualOldTape decl := by
  have readback : ∀ roster (same : roster = [decl]),
      let t : CandidateTape s root roster := same.symm ▸ .next (.matched originalCandidate) .nil
      t.waits = false ∧ t.live = [decl] := by
    intro roster same
    cases same
    exact ⟨rfl,rfl⟩
  obtain ⟨idle,winning⟩ := readback _ exact_only_visible
  exact ⟨no_old_root_cycle_on_the_actual_lower_demand,idle,winning⟩

end Yulang.G20OriginalEnd534.ActualRawThree
