import Yulang.GeneralDeclarativeI65I74OriginalG03bFiniteReturnSearch566
import Yulang.GeneralDeclarativeI65I74OriginalG03bOrdinaryFixture566

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalG03b565
open FiniteWitness566
open RetainedFull445 (FullProblem)
open WhereSites450 (ParentSelection)
open WhereSites450.OriginalCohorts451 (ActualPoint)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open GeneralDeclarativeGraphRows321 (observed)

/-- The optional finder returns a proof wire exactly at the positive roots
of the immutable ordinary after-state contract. -/
theorem find_original_after_iff_legacy_cycle566 {p : FullProblem} (parent : ParentSelection p.old)
    (s : RawState565) (closed : ClosedOrdinaryPhase565 s) (i : Nat) (q : I72.Request)
    (point : ActualPoint q) (written : parent.children[i]? = some q) :
    (∃ wire, findOriginalPositive566 (readFreshAfterGraph566 parent s) i = some wire) ↔
      AliasCycle s (observed s) point.center :=
  (findOriginalPositive_exists_iff566 _ _).trans (original_child_return566 parent s closed i q point written)

namespace Fixture566

theorem optional_search_replays_changed_original_positions566 :
    (∃ wire, findOriginalPositive566 beforeGraph 0 = some wire) ∧
    findOriginalPositive566 beforeGraph 1 = none ∧
    (∃ wire, findOriginalPositive566 afterGraph 0 = some wire) ∧
    (∃ wire, findOriginalPositive566 afterGraph 1 = some wire) ∧
    findOriginalPositive566 afterGraph 2 = none ∧
    findOriginalPositive566 afterGraph 3 = none := by
  refine ⟨(findOriginalPositive_exists_iff566 _ _).mpr ⟨oldOne,real_after_wire_controls566.1⟩,
    ?_,(findOriginalPositive_exists_iff566 _ _).mpr ⟨newOne,real_after_wire_controls566.2.2.1⟩,
    (findOriginalPositive_exists_iff566 _ _).mpr ⟨newSix,real_after_wire_controls566.2.2.2.1⟩,
    ?_,?_⟩
  · cases out : findOriginalPositive566 beforeGraph 1 with
    | none => rfl
    | some w => exact (before_six_not_legacy_cycle566
        ((find_original_after_iff_legacy_cycle566 parent before before_closed566 1 right rightPoint rfl).mp
          ⟨w,out⟩)).elim
  · cases out : findOriginalPositive566 afterGraph 2 with
    | none => rfl
    | some w => exact (third_still_not_legacy_cycle566
        ((find_original_after_iff_legacy_cycle566 parent after after_closed566 2 third thirdPoint rfl).mp
          ⟨w,out⟩)).elim
  · cases out : findOriginalPositive566 afterGraph 3 with
    | none => rfl
    | some w =>
      have h := (checkOriginalReturn566_exact afterGraph 3 w).mp (foundOriginalPositive_sound566 _ _ out)
      rcases h with ⟨q,_,written,_⟩
      change (none : Option (Nat × I72.Request)) = some (3,q) at written
      cases written

open GeneralDeclarativeCaptureClosure320 (withOrdinary)

def oneDirection : RawState565 := withOrdinary before [.tyLe (.var 1) (.var 6)]
def oneDirectionGraph : FreshAfterGraph565 := readFreshAfterGraph566 parent oneDirection

theorem no_return_for_single_comparison566 :
    ¬AliasCycle oneDirection (observed oneDirection) 6 :=
  SplitEscape446.checked_split_escape_excludes_exact_raw_K2446
    (s := oneDirection) (site := 6) (w := cut [2,1,2,2,2,2,0,2]) (by decide +kernel)

theorem oneDirection_closed566 : ClosedOrdinaryPhase565 oneDirection := by
  constructor
  · intro atom used
    change atom ∈ [self 1,self 6,self 4,self 2,.tyLe (.var 1) (.var 6)] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,_,rfl⟩
  · exact before_closed566.equations

theorem one_direction_does_not_emit_optional_wire566 :
    findOriginalPositive566 oneDirectionGraph 1 = none := by
  cases out : findOriginalPositive566 oneDirectionGraph 1 with
  | none => rfl
  | some w => exact (no_return_for_single_comparison566
      ((find_original_after_iff_legacy_cycle566 parent oneDirection oneDirection_closed566
        1 right rightPoint rfl).mp ⟨w,out⟩)).elim

end Fixture566
end Yulang.GeneralDeclarativeI65.I72.OriginalG03b565
