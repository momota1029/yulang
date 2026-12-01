import Yulang.GeneralDeclarativeI65I74G17Wire531
import Yulang.GeneralDeclarativeI65I74RetainSelected445
import Yulang.GeneralDeclarativeI65I72TypedTargetRows403
import Yulang.GeneralDeclarativeI65I74PendingAssociatedSource434

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
open GeneralDeclarativeI65 (Origin OriginRoute)
open CommonRoleOutermostResolver (Tree Summarizes)
open RetainedFull445 (eventRow)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open PendingAssociated434 (sourceInput434)

def inputSite531 (q : Request) (i : Fin q.demand.arguments.length) : PhysicalSite531 :=
  ⟨q.occurrence,q.demand.role,.argument,i.val,q.demand.arguments[i].lower⟩

def outputSite531 (q : Request) (i : Fin q.demand.outputs.length) : PhysicalSite531 :=
  ⟨q.occurrence,q.demand.role,.emitted,i.val,q.demand.outputs[i].target⟩

/-- Exact existing authored row and route, indexed by the physical
origin list, not by a solver assignment or a coincident constructor. -/
structure AuthoredHeadReceipt531 (s : State) (site : PhysicalSite531) where
  source : Origin
  origAt : s.core.origins[site.ordinal]? = some source
  atIssuer : source.issuer = site.occurrence
  flavor : site.kind = .argument
  sameTarget : OriginRoute s.core source site.lower
  key : Nat
  payload : Nat
  actual : source.endpoint = sourceInput434 key payload

abbrev PortAuthority531 (s : State) := PhysicalSite531 → OutputNeed s → Prop

/-- This is an already granted old scoped port, not a rule for
issuing one. An exact previous completed trace and typed output must
live in the same logical state; syntactic raw retention alone does
not imply either completion or permission. -/
structure CompletedHeadReceipt531 (R : SourcePrimitives) (s : FullState)
    (allow : PortAuthority531 s.base) (site : PhysicalSite531) where
  need : OutputNeed s.base
  producerEvent : Event s.base need.producer
  completionTree : Tree
  completion : SourceTrace R s.base need.producer completionTree (some producerEvent)
  dictionary : Summarizes completionTree (.selected need.dictionary)
  actualOutput : (producerEvent.outputs need.ordinal).receipt = need.expected
  allowed : allow site need
  physical : site = outputSite531 need.producer need.ordinal
  key : Nat
  args : List Expr
  typed : fixedValueCode403 (producerEvent.outputs need.ordinal).rhs = some (.nominal key args)
  kept : eventRow producerEvent need.ordinal ∈ s.retained ∨
    ∃ (atRow : Nat), s.base.core.current.ordinary.equations[atRow]? = some ⟨site.lower,.nominal key args⟩

/-- Same Event output location can be retained by ordinary constraints
and have an actual pending child before completion. It remains a
speculative dependency; this type grants no head read. -/
structure UnfinishedHeadReceipt531 (R : SourcePrimitives) (s : FullState)
    (site : PhysicalSite531) where
  owner : Request
  parent : Event s.base owner
  output : Fin owner.demand.outputs.length
  physical : site = outputSite531 owner output
  child : Request
  childOrdinal : Nat
  atChild : parent.kids[childOrdinal]? = some child
  openChild : SourceTrace R s.base child .pending none
  key : Nat
  args : List Expr
  typed : fixedValueCode403 (parent.outputs output).rhs = some (.nominal key args)
  kept : eventRow parent output ∈ s.retained ∨
    ∃ (atRow : Nat), s.base.core.current.ordinary.equations[atRow]? = some ⟨site.lower,.nominal key args⟩

structure OriginalSupportScope531 (R : SourcePrimitives) (s : FullState) (q : Request)
    (allow : PortAuthority531 s.base) (arc : PhysicalSite531 → PhysicalSite531 → Prop) where
  w : SupportWire531
  root : Nat
  argument : Fin q.demand.arguments.length
  address : ∃ c : Cell531, w.cells[root]? = some c ∧ c.site = inputSite531 q argument
  authored : ∀ (i : Nat) (c : Cell531), w.cells[i]? = some c → (c.mark = .authored ↔ Nonempty (AuthoredHeadReceipt531 s.base c.site))
  completed : ∀ (i : Nat) (c : Cell531), w.cells[i]? = some c → (c.mark = .completed ↔ Nonempty (CompletedHeadReceipt531 R s allow c.site))
  incomplete : ∀ (i : Nat) (c : Cell531), w.cells[i]? = some c → c.mark = .unfinished →
    Nonempty (UnfinishedHeadReceipt531 R s c.site)
  arcs : ∀ (i j : Nat) (c d : Cell531), w.cells[i]? = some c → w.cells[j]? = some d →
    ((i,j) ∈ w.edges ↔ arc c.site d.site)

theorem actual_authored_ground_is_at_exact_issuer_and_typed_target531 {s : State} {site : PhysicalSite531}
    (a : AuthoredHeadReceipt531 s site) :
    a.source ∈ s.core.origins ∧ a.source.issuer = site.occurrence ∧
      OriginRoute s.core a.source site.lower ∧ a.source.endpoint = sourceInput434 a.key a.payload :=
  ⟨List.mem_of_getElem? a.origAt,a.atIssuer,a.sameTarget,a.actual⟩

theorem completed_ground_retains_actual_receipt_and_independent_authority531
    {R : SourcePrimitives} {s : FullState} {allow : PortAuthority531 s.base} {site : PhysicalSite531}
    (a : CompletedHeadReceipt531 R s allow site) :
    allow site a.need ∧ (a.producerEvent.outputs a.need.ordinal).receipt = a.need.expected ∧
      Nonempty (SourceTrace R s.base a.need.producer a.completionTree (some a.producerEvent)) :=
  ⟨a.allowed,a.actualOutput,⟨a.completion⟩⟩

theorem exact_pending_explanation_contains_a_genuine_unfinished_source_and_its_own_path531
    {R : SourcePrimitives} {s : FullState} {q : Request} {allow : PortAuthority531 s.base}
    {arc : PhysicalSite531 → PhysicalSite531 → Prop}
    (a : OriginalSupportScope531 R s q allow arc)
    (pending : rawPending531 s.base q a.w.table a.root = .genuinePending) :
    ∃ i c, a.w.cells[i]? = some c ∧ Path531 a.w.table a.root i ∧
      Nonempty (UnfinishedHeadReceipt531 R s c.site) := by
  obtain ⟨_,_,i,_,path,mark⟩ := (raw_safe_genuine_pending_is_not_a_missing_head_observation531 ..).mp pending
  obtain ⟨c,hit,exactMark⟩ := (source_mark_recovers_its_actual_cell_not_a_same_value_cell531 ..).mp mark
  exact ⟨i,c,hit,path,a.incomplete i c hit exactMark⟩

theorem no_admitted_actual_independent_root_can_still_have_a_genuine_pending_report531
    {R : SourcePrimitives} {s : FullState} {q : Request} {allow : PortAuthority531 s.base}
    {arc : PhysicalSite531 → PhysicalSite531 → Prop}
    (a : OriginalSupportScope531 R s q allow arc)
    (pending : rawPending531 s.base q a.w.table a.root = .genuinePending)
    {i c} (hit : a.w.cells[i]? = some c) (path : Path531 a.w.table a.root i) :
    ¬ Nonempty (AuthoredHeadReceipt531 s.base c.site) ∧ ¬ Nonempty (CompletedHeadReceipt531 R s allow c.site) := by
  have no := ((raw_safe_genuine_pending_is_not_a_missing_head_observation531 ..).mp pending).2.1
  have bound := List.mem_range.mpr (List.getElem?_eq_some_iff.mp hit).1
  constructor
  · intro seed
    exact no (.inl ⟨i,bound,path,(source_mark_recovers_its_actual_cell_not_a_same_value_cell531 ..).mpr
      ⟨c,hit,(a.authored i c hit).mpr seed⟩⟩)
  · intro seed
    exact no (.inr ⟨i,bound,path,(source_mark_recovers_its_actual_cell_not_a_same_value_cell531 ..).mpr
      ⟨c,hit,(a.completed i c hit).mpr seed⟩⟩)

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
