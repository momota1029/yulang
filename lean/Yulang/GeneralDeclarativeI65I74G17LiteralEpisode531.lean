import Yulang.GeneralDeclarativeI65I74G17OriginalReceipts531
import Yulang.GeneralDeclarativeI65I74PendingAssociatedRawGraph434

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
open GeneralDeclarativeI65 (OriginRoute)
open PendingAssociated434

def literalChildInput531 {s q} (a : OriginalPendingWhere434 s q) :
    Fin q.demand.arguments.length :=
  ⟨0,by simp [a.episode.targetArg]⟩

def originalChildCompletionSite531 {s q} (a : OriginalPendingWhere434 s q) : PhysicalSite531 :=
  ⟨q.occurrence,q.demand.role,.completion,0,a.episode.b⟩

def independentParentSeedSite531 {s q} (a : OriginalPendingWhere434 s q) : PhysicalSite531 :=
  ⟨a.episode.seed.issuer,a.parent.demand.role,.argument,0,a.episode.seed.slot⟩

/-- Source rules of the existing C434 actual episode: head needs old
parent output, which needs the actual child to finish, which in turn
needs the head. The independently authored parent's head is retained
as its own separate site, not the child's head. -/
def literalEpisodeTape531 {s q} (a : OriginalPendingWhere434 s q) : SupportWire531 :=
  ⟨[⟨inputSite531 q (literalChildInput531 a),.structural⟩,
    ⟨outputSite531 a.parent a.out,.unfinished⟩,
    ⟨originalChildCompletionSite531 a,.structural⟩,
    ⟨independentParentSeedSite531 a,.authored⟩],[(0,1),(1,2),(2,0)]⟩

theorem same_original_parent_seed_is_an_authored_typed_receipt531 {s q}
    (a : OriginalPendingWhere434 s q) :
    Nonempty (AuthoredHeadReceipt531 s (independentParentSeedSite531 a)) := by
  refine ⟨⟨a.episode.seed,?_,rfl,rfl,.direct,a.episode.key,a.episode.a,a.episode.seedSyntax⟩⟩
  change s.core.origins[0]? = some a.episode.seed
  rw [a.episode.onlySeed]
  rfl

def actualLiteralUnfinished531 {s q} (a : OriginalPendingWhere434 s q) (safe : ¬ RootCycle s q) :
    UnfinishedHeadReceipt531 R17.named426 (liftState s) (outputSite531 a.parent a.out) := by
  refine ⟨a.parent,a.event,a.out,rfl,q,0,?_,
    .other .pending safe (.inr ⟨rfl,rfl,⟨a⟩⟩) .nil,
    a.episode.key,[.variable a.episode.b],a.rawRhs,.inr ⟨1,?_⟩⟩
  · rw [a.originalChild]
    rfl
  · change s.core.current.ordinary.equations[1]? = some
      ⟨a.parent.demand.outputs[a.out].target,.nominal a.episode.key [.variable a.episode.b]⟩
    rw [a.episode.exactRows,a.exactTarget]
    rfl

theorem literal_episode_keeps_the_exact_unfinished_output_and_single_original_child531 {s q}
    (a : OriginalPendingWhere434 s q) (safe : ¬ RootCycle s q) :
    (literalEpisodeTape531 a).cells[1]? = some ⟨outputSite531 a.parent a.out,.unfinished⟩ ∧
    Nonempty (UnfinishedHeadReceipt531 R17.named426 (liftState s) (outputSite531 a.parent a.out)) ∧
    q.occurrence = a.parent.occurrence ++ [0] := by
  exact ⟨rfl,⟨actualLiteralUnfinished531 a safe⟩,a.childOrdinal⟩

theorem checked_literal_episode_is_exactly_inside_a_real_cycle531 {s q}
    (a : OriginalPendingWhere434 s q) (safe : ¬ RootCycle s q) :
    rawPending531 s q (literalEpisodeTape531 a).table 0 = .genuinePending ∧
    (exactReport531 s q (literalEpisodeTape531 a) 0).shape = some .insideCycle := by
  have pending : scopedStatus531 false (literalEpisodeTape531 a).table 0 = .genuinePending := by
    rfl
  have rawFalse : OpenTail414.checkRawDemandCycle496 s.core.current.ordinary q.demand = false := by
    cases h : OpenTail414.checkRawDemandCycle496 s.core.current.ordinary q.demand with
    | false => rfl
    | true => exact (safe ((OpenTail414.check_raw_demand_cycle_exact496 ..).mp h)).elim
  have same : rawPending531 s q (literalEpisodeTape531 a).table 0 = .genuinePending := by
    simpa only [rawPending531,rawFalse] using pending
  exact ⟨same,by simp [exactReport531,same]; rfl⟩

theorem real_C434_controls_keep_written_equation_but_not_completed_override531
    {s q} (a : OriginalPendingWhere434 s q) :
    s.core.current.ordinary.equations[1]? =
      some ⟨a.episode.a,.nominal a.episode.key [.variable a.episode.b]⟩ ∧
    ¬ HasEpisodeFact434 a.episode.seed.slot a.episode.a (.head a.episode.a) := by
  exact ⟨by rw [a.episode.exactRows]; rfl,(pending_episode_cannot_use_its_own_produced_head434 a.episode).1⟩

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
