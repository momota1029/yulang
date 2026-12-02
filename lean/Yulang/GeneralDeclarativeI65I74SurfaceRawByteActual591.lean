import Yulang.GeneralDeclarativeI65I74SurfaceRawByteReceipts591
import Yulang.GeneralDeclarativeI65I74SurfaceS2SeedExact575
import Yulang.GeneralDeclarativeI65I74SurfaceS2KeepExact575

/-! Original files exercise every authored raw-origin case. The equation
index of the very same recursive RHS is different in Seed and Keep. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

open Positive S1.S2 S1.S2.S3

def seedReceiver : RawEquationSeed := ⟨0, RootRow 10,.receiver⟩
def seedEnumItem : RawEquationSeed := ⟨1, NamedItemRow 10 0,.enumItem 0⟩
def seedRecursive : RawEquationSeed :=
  ⟨2, RecRhsRow 9 Positive575.writtenLoop,.recursiveRhs 9⟩
def keepRecursive : RawEquationSeed :=
  ⟨1, RecRhsRow 9 Positive575.writtenLoop,.recursiveRhs 9⟩

private theorem seed_raw_seeds :
    Raw578.seeds seedFile 10 seedCall = [seedReceiver,seedEnumItem,seedRecursive] := rfl

theorem each_actual_seed_equation_has_exact_raw_byte_receipts :
    (Seed575.seedTypedPrefix.equations[0]? = some seedReceiver.row ∧
      RawSourceBytes seedFile 10 seedCall seedReceiver) ∧
    (Seed575.seedTypedPrefix.equations[1]? = some seedEnumItem.row ∧
      RawSourceBytes seedFile 10 seedCall seedEnumItem) ∧
    (Seed575.seedTypedPrefix.equations[2]? = some seedRecursive.row ∧
      RawSourceBytes seedFile 10 seedCall seedRecursive) := by
  have eq : Seed575.seedTypedPrefix.equations = Raw576.equations seedFile 10 seedCall := rfl
  have read {a} (h : a ∈ [seedReceiver,seedEnumItem,seedRecursive]) :=
    raw_seed_has_exact_authored_bytes seed_scope seed_call eq (seed_raw_seeds.symm ▸ h)
  exact ⟨read (a := seedReceiver) (by simp), read (a := seedEnumItem) (by simp),
    read (a := seedRecursive) (by simp)⟩

theorem same_recursive_source_has_distinct_stage_equation_indices_in_seed_and_keep :
    seedRecursive.row = keepRecursive.row ∧ seedRecursive.tag = keepRecursive.tag ∧
    seedRecursive.ordinal ≠ keepRecursive.ordinal ∧
    Keep575.keepTypedPrefix.equations[1]? = some keepRecursive.row ∧
      RawSourceBytes captureFile 10 captureCall keepRecursive := by
  have eq : Keep575.keepTypedPrefix.equations = Raw576.equations captureFile 10 captureCall := rfl
  have s : Raw578.seeds captureFile 10 captureCall = [⟨0,RootRow 10,.receiver⟩,keepRecursive] := rfl
  refine ⟨rfl,rfl,by decide,raw_seed_has_exact_authored_bytes (a := keepRecursive) capture_scope capture_call eq ?_⟩
  rw [s]
  simp

set_option maxRecDepth 18000 in
theorem actual_seed_and_keep_origins_read_the_exact_call_tokens :
    BytesAt seedFile ⟨456,480⟩ "[seed::one].show_pack ()" ∧
    BytesAt seedFile ⟨457,466⟩ "seed::one" ∧
    BytesAt captureFile ⟨456,472⟩ "[loop 0].keep ()" ∧
    BytesAt captureFile ⟨457,463⟩ "loop 0" ∧
    BytesAt captureFile ⟨428,442⟩ "{next: loop n}" := by decide +kernel

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
