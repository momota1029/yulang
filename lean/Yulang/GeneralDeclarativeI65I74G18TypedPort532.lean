import Yulang.GeneralDeclarativeI65I74G18OriginalPath532

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
open CommonRoleOutermostResolver (Tree Summarizes Result Dictionary)
open RetainedFull445 (eventRow)
open OriginalHandoff530 (traceRows530 rowWrite530 eventWrite530 appendActualHandoff530
  all_and_only_original_and_new_row_obligations_after_append530)

structure OriginalCompleted532 (R : SourcePrimitives) (s : State) where
  need : OutputNeed s
  seen : ExactOutputSupport R s need

def originalCompletedAt532 {R s needs} (f : SupportForest R s needs)
    (i : Nat) {n : OutputNeed s} (hit : needs[i]? = some n) : OriginalCompleted532 R s :=
  ⟨n,f.atOriginal i hit⟩

/-- Exact typed source, actual where path, and root and terminal
summaries. All are independent of fitting models and the offered report. -/
structure OriginalCompletedOutput532 {R : SourcePrimitives} {s : State}
    (root : OriginalCompleted532 R s) where
  path : List Nat
  producer : Request
  diag : Tree
  event : Event s producer
  source : SourceTrace R s producer diag (some event)
  atOriginal : CompletedWherePath532 R s root.seen.source path source
  dictionary : Dictionary
  complete : Summarizes diag (.selected dictionary)
  output : Fin producer.demand.outputs.length

def OriginalCompletedOutput532.row {R : SourcePrimitives} {s : State}
    {root : OriginalCompleted532 R s} (out : OriginalCompletedOutput532 root) : RetainedEquation s :=
  eventRow out.event out.output

def OriginalCompletedOutput532.wire {R : SourcePrimitives} {s : State}
    {root : OriginalCompleted532 R s} (out : OriginalCompletedOutput532 root) : Check408.Write :=
  eventWrite530 out.event out.output

theorem original_completed_output_wire_is_exact_typed_row532
    {R : SourcePrimitives} {s : State} {root : OriginalCompleted532 R s}
    (out : OriginalCompletedOutput532 root) : rowWrite530 out.row = out.wire := rfl

def completedRootOutput532 {R : SourcePrimitives} {s : State}
    (root : OriginalCompleted532 R s) : OriginalCompletedOutput532 root :=
  ⟨[],root.need.producer,root.seen.diagnostic,root.seen.event,root.seen.source,
    .here _,root.need.dictionary,root.seen.completion,root.need.ordinal⟩

theorem exact_original_event_comes_from_completed_support_forest532
    {R : SourcePrimitives} {s : State} {needs}
    (f : SupportForest R s needs) (i : Nat) {n : OutputNeed s} (hit : needs[i]? = some n) :
    ((completedRootOutput532 (originalCompletedAt532 f i hit)).row.output).receipt = n.expected :=
  (f.atOriginal i hit).sameTypedOutput

noncomputable def completedPost532 {R : SourcePrimitives} (pre : FullState)
    (root : OriginalCompleted532 R pre.base) : FullState :=
  appendActualHandoff530 pre (traceRows530 root.seen.source)

theorem original_output_is_in_the_same_completed_trace532
    {R : SourcePrimitives} {s : State} {root : OriginalCompleted532 R s}
    (out : OriginalCompletedOutput532 root) : out.row ∈ traceRows530 root.seen.source :=
  finite_completed_where_path_keeps_its_exact_typed_B6_row532 out.atOriginal out.output

/-- Current replay is typed by the exact append. In addition to
membership, take the concrete ledger index, to prevent switching
between distinct retained physical rows at an equal logical target. -/
structure PositionalRetention532 {R : SourcePrimitives} (pre : FullState)
    {root : OriginalCompleted532 R pre.base} (out : OriginalCompletedOutput532 root) where
  position : Nat
  added : pre.retained.length ≤ position
  exactRow : (completedPost532 pre root).retained[position]? = some out.row

theorem original_output_has_a_literal_postwrite_position532 {R : SourcePrimitives}
    (pre : FullState) {root : OriginalCompleted532 R pre.base}
    (out : OriginalCompletedOutput532 root) : Nonempty (PositionalRetention532 pre out) := by
  obtain ⟨i,h,hit⟩ := List.mem_iff_getElem.mp (original_output_is_in_the_same_completed_trace532 out)
  exact ⟨⟨pre.retained.length+i, Nat.le_add_right .., by
    change (pre.retained ++ traceRows530 root.seen.source)[pre.retained.length+i]? = _
    simp [Nat.add_sub_cancel_left,h,hit]⟩⟩

theorem postwrite_position_gives_same_model_meaning_not_earlier_permission532
    {R : SourcePrimitives} (pre : FullState) {root : OriginalCompleted532 R pre.base}
    {out : OriginalCompletedOutput532 root} (_pin : PositionalRetention532 pre out)
    (m : Model) (fit : FitsFull (completedPost532 pre root) m) : out.row.Means m := by
  exact fit.2 _ (List.mem_of_getElem? _pin.exactRow)

end Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
