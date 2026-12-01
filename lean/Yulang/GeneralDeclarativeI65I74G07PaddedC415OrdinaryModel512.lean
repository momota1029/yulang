import Yulang.GeneralDeclarativeI65I74G07PaddedAuthoredC415Fixture512
import Yulang.GeneralDeclarativeI65I74G07ClosedRankGapModelBoundary512

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511

open GeneralNominalCommonBridge (Assignment)
open GeneralDeclarativeHead320 (Models)
open CommonNominalFullCarrier (Ty record subtype_refl)

def originalPaddedC415Assignment512 : Assignment := fun n =>
  let strTail : Ty := record 21 (.base .str) .emptyRecord
  let t := match n with
    | 0 => record 20 (.base .int) strTail
    | 1 => .base .int
    | 2 => .base .str
    | 3 => strTail
    | _ => .bottom
  (t,Common.rowEmpty)

theorem every_padded_authored_benchmark_has_a_real_original_ordinary_assignment512 (padding : Nat) :
    Models (paddedOrdinary512 padding) originalPaddedC415Assignment512 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a impossible
    cases impossible
  · intro pair impossible
    cases impossible
  · intro e used
    change e ∈ [rootRow,xRow,yRow,tailRow,splitRow] ++ [⟨padding+4,.variable (padding+4)⟩] at used
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨subtype_refl _,subtype_refl _⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511
